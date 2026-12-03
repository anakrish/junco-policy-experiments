// Copyright (c) Microsoft Corporation.
// Licensed under the MIT License.

//! Gate: a `Monitor` is a cache of **one** store's history, and it refuses to answer about another.
//!
//! **The defect (class D1 — identity).** `Monitor::commit` and `Monitor::decide` each take
//! a fresh `&Store`, and the monitor's carriers are keyed by **rule index** (`self.slots[i]`) — there is
//! no store anywhere in the key. The monitor did record `Store::revision()` (`revision_seen`), and the
//! decide path destructured it away (`revision_seen: _`) without ever comparing it. Measured on this
//! tree before the fix (probe `storemix`, and reproduced by the mutant below): one rule `deny_hot`
//! partitioned `by: who`, one key `7`:
//!
//! | ask | verdict before |
//! |---|---|
//! | store A: 4 events for key 7, committed | `Deny` — correct |
//! | **store B: empty (`len = 0`), same monitor, same key** | **`Deny`** — a verdict about a history B never held |
//! | store B with a fresh `Monitor` | `Allow` — correct, and the shape of the remedy |
//!
//! **Why `revision` could not carry this, and no cheaper check can.** `revision` restarts at 0 for every
//! new store, so a brand-new store can look exactly like a store the monitor already read; and two
//! independent stores pass through the same revision values on the way up. Comparing "is the revision
//! non-monotonic" (the partial measure the finding suggests) refuses some collisions and passes others —
//! it is a heuristic where an identity is required. So `Store` mints a token at construction
//! (`Store::store_id`, from a process-global counter) and the monitor keeps the token of the store its
//! carriers were built from. That is D1's law stated where it bites: **an identity a cache leans on has
//! to be part of the cache's key.**
//!
//! **What enforces it now.** Three surfaces call `Monitor::note_store`: `commit` (folds nothing),
//! `rebuild` (repairs nothing, returns `Err`), and the ask (`Uncertified(StoreIdentity)`, counted by
//! `Report::store_mismatch`, naming both tokens and the remedy). The first two are counted too, on
//! purpose: the original fault was not only the wrong verdict but that *nothing refuses, nothing is
//! published and no counter moves*, and a refusal an operator only sees if they happen to ask is not a
//! published refusal. A mismatch **latches**: a later `commit` against the original store does not clear
//! it, because a monitor that has been shown two histories must not be laundered back into answering
//! from whichever it touched last.
//!
//! **Two decisions the finding did not make, both arm-pinned below.**
//!
//! * A **clone is the same lineage**: `Store: Clone` copies the token, because the property the carriers
//!   depend on is the history they were folded from, and a clone carries that history. Two stores minted
//!   separately never share a token, and that is the misuse.
//! * **Retention is not a new store.** `truncate_front` moves `revision` and `dropped`, and the monitor
//!   keeps answering — the token identifies the store, not its contents. Confusing the two would turn the
//!   existing (correct) `Uncertified(Truncated)` path into a bogus identity refusal.
//!
//! **Mutation control: `fault-store-identity-ignored`** removes the *comparison* only — the store still
//! mints its token, the monitor binds nothing and never disagrees, so the original measurements come back
//! verbatim. Arms that depend on the refusal go red; the controls (fresh monitor, retention, clone,
//! stateless `decide`) stay green by design, because they pin that the check is about the cache rather
//! than a tax on every call.
//!
//! Run: `cargo test --release --offline --test fault_store_identity`
//! Red demo: `cargo test --release --offline --features fault-store-identity-ignored --test fault_store_identity`

use jtl0::admit::{load, Caps, Mode, Policy, Rule};
use jtl0::eval::{decide as decide_stateless, Monitor, UncertifiedWhy, Verdict};
use jtl0::guard::{g_cmp, g_field, g_lit, CmpOp};
use jtl0::pattern;
use jtl0::report::Report;
use jtl0::store::{NO_STORE, Store};
use jtl0::value::{Event, Schema, Sort, Value};

const FIELDS: &[(&str, Sort)] = &[("who", Sort::Int), ("n", Sort::Int)];

fn schema() -> Schema {
    let mut s = Schema::new();
    s.add_kind("e", FIELDS).expect("panic-ok: fixture kind");
    s
}

fn caps() -> Caps {
    Caps {
        max_rules: 8,
        max_window: 64,
        ..Caps::default()
    }
}

/// `deny_hot`: forbid on `e` where `n == 1`, partitioned `by: who` — the originally reported rule, so a match can
/// only come from a carrier, and the carriers are the thing that must not cross stores. Int coordinates
/// on purpose: no text values anywhere, so the text-table check is inert in this gate and the two
/// refusals cannot be confused with each other.
fn policy_keyed_by_who() -> Policy {
    let mut p = Policy::new(schema());
    let g = p.add_guard("hot", g_cmp(g_field("n"), CmpOp::Eq, g_lit(Value::Int(1))));
    p.add_rule(
        Rule::new("deny_hot", Mode::Forbid, pattern::past(1, 4, g))
            .partitioned(&["who"], &[])
            .on_kind(0),
    );
    p
}

/// `events` events for key `7` with `n = 1`, i.e. a history the rule denies against.
fn store_with(events: usize, horizon: usize) -> Store {
    let sch = schema();
    let mut st = Store::new(horizon);
    for _ in 0..events {
        let ev = sch
            .build_event("e", &[("who", Value::Int(7)), ("n", Value::Int(1))])
            .expect("panic-ok: fixture event over a constant schema");
        st.append(&sch, &ev).expect("panic-ok: fixture append");
    }
    st
}

fn candidate() -> Event {
    Event::new(0, vec![Value::Int(7), Value::Int(1)])
}

fn label(v: &Verdict) -> &'static str {
    match v {
        Verdict::Allow => "allow",
        Verdict::Deny(_) => "deny",
        Verdict::Uncertified(_) => "uncertified",
    }
}

fn ask(
    mon: &mut Monitor,
    l: &jtl0::admit::LoadedPolicy,
    st: &Store,
    rep: &mut Report,
) -> Verdict {
    let mut cand = candidate();
    mon.decide(l, st, "deny_hot", &mut cand, 1 << 20, rep)
}

/// Loaded once, used by every arm: the policy is not the variable here.
fn loaded() -> jtl0::admit::LoadedPolicy {
    let out = load(&policy_keyed_by_who(), &caps(), 32);
    assert!(out.accepted(), "panic-ok: fixture: {:?}", out.refusals);
    out.loaded
}

// ------------------------------------------------------ the finding's three arms ----

/// The middle row of the original measurements, and the reason this is a correctness finding rather than a hygiene one:
/// before the fix, an empty store was answered `Deny` because the monitor had been committed against a
/// different, non-empty one. Now the ask is refused, both stores are named, and the counter moves.
#[test]
fn an_ask_about_another_store_is_uncertified_never_denied() {
    let l = loaded();
    let a = store_with(4, 32);
    let mut b = store_with(0, 32);
    assert_ne!(a.store_id(), b.store_id(), "two stores, two tokens");

    let mut mon = Monitor::new(&l);
    let mut rep = Report::default();
    mon.commit(&l, &a, &mut rep);
    let v = ask(&mut mon, &l, &b, &mut rep);
    println!(
        "G-store-identity mix: bound {}, asked {} (b len {}) -> {} (counter {})",
        a.store_id(),
        b.store_id(),
        b.len(),
        label(&v),
        rep.store_mismatch
    );
    let u = match &v {
        Verdict::Uncertified(u) => u,
        other => panic!(
            "an ask about a store the monitor was not built from must be refused; this build returned \
             {} on an empty store — the store-identity bug is back",
            label(other)
        ),
    };
    assert_eq!(u.why, UncertifiedWhy::StoreIdentity, "the reason class: {u:?}");
    assert_eq!(u.rule_id, "deny_hot");
    let both = format!("{} {} {}", u.measured, u.note, u.cap);
    assert!(
        both.contains(&format!("{}", a.store_id())) && both.contains(&format!("{}", b.store_id())),
        "the refusal has to name both stores or the caller cannot tell which pairing it built: {both}"
    );
    assert!(
        u.note.contains("Monitor") && u.note.contains("fresh monitor"),
        "the note must give the remedy, which is a new monitor rather than another commit: {}",
        u.note
    );
    assert!(u.cap.contains("one store per monitor"), "the cap names the law: {}", u.cap);
    assert_eq!(
        rep.store_mismatch, 1,
        "the commit that bound store A plus one refused ask: exactly one refusal surface"
    );
}

/// The wrong `Deny` was measured at **commit** time too: the foreign store's events were folded
/// into carriers that had been keyed to another history, and nothing said so. Now a `commit` this
/// monitor will not engage folds nothing, advances no cursor, and is counted — so an operator sees the
/// refusal in the report without having to ask a question first.
#[test]
fn a_commit_against_another_store_folds_nothing_and_is_counted() {
    let l = loaded();
    let a = store_with(2, 32);
    let b = store_with(3, 32);
    let mut mon = Monitor::new(&l);
    let mut rep = Report::default();
    mon.commit(&l, &a, &mut rep);
    let scans_after_a = rep.commit_store_scans;
    assert!(scans_after_a > 0, "panic-ok: the bound store must have been folded");
    mon.commit(&l, &b, &mut rep);
    println!(
        "G-store-identity commit refusal: commit_store_scans {scans_after_a} -> {} (counter {})",
        rep.commit_store_scans,
        rep.store_mismatch
    );
    assert_eq!(
        rep.commit_store_scans, scans_after_a,
        "the foreign commit folded nothing: no scan, no splice of two histories into one carrier"
    );
    assert_eq!(rep.store_mismatch, 1, "and it is published, not silently skipped");

    // The ask afterwards says what happened, in words.
    let v = ask(&mut mon, &l, &b, &mut rep);
    assert!(
        matches!(&v, Verdict::Uncertified(u) if u.why == UncertifiedWhy::StoreIdentity),
        "the ask must report the same refusal, not a verdict assembled from two histories: {v:?}"
    );
    assert_eq!(rep.store_mismatch, 2, "commit + ask, two surfaces, two counts");
}

/// `rebuild` is the repair surface, and a repair against the wrong store is the bug dressed as the
/// remedy: it would rebuild the carriers from a history the first store never held. Refused before a
/// step is charged, with the policy-scope rule id (`admit`'s convention for "not about one rule").
#[test]
fn a_rebuild_against_another_store_repairs_nothing_and_says_so() {
    let l = loaded();
    let a = store_with(2, 32);
    let b = store_with(2, 32);
    let mut mon = Monitor::new(&l);
    let mut rep = Report::default();
    mon.commit(&l, &a, &mut rep);
    let steps_before = rep.commit_steps;
    let r = mon.rebuild(&l, &b, 1 << 20, &mut rep);
    println!(
        "G-store-identity rebuild refusal: {:?} (commit_steps {steps_before} -> {}, counter {})",
        r.as_ref().err().map(|u| (u.rule_id.as_str(), u.why)),
        rep.commit_steps,
        rep.store_mismatch
    );
    let u = r.expect_err("a rebuild over a foreign store must be refused, not performed");
    assert_eq!(u.why, UncertifiedWhy::StoreIdentity);
    assert_eq!(
        u.rule_id, "<policy>",
        "rebuild is a whole-policy call: the refusal is policy-scoped, like admit's TooManyRules"
    );
    assert_eq!(
        rep.commit_steps, steps_before,
        "a refusal that did no work charges no work"
    );
    assert_eq!(rep.store_mismatch, 1);
}

// ------------------------------------------------- the latch, and what it refuses ----

/// A monitor that has been shown two histories does not go back to answering because the first store
/// came back. Without the latch, a host could commit A, poke at B, commit A again, and get verdicts
/// whose provenance depends on the order it happened to call things in.
#[test]
fn the_mismatch_latches_and_the_original_store_does_not_clear_it() {
    let l = loaded();
    let a = store_with(4, 32);
    let b = store_with(0, 32);
    let mut mon = Monitor::new(&l);
    let mut rep = Report::default();
    mon.commit(&l, &a, &mut rep);
    let v1 = ask(&mut mon, &l, &b, &mut rep);
    mon.commit(&l, &a, &mut rep);
    let v2 = ask(&mut mon, &l, &a, &mut rep);
    println!(
        "G-store-identity latch: ask(B) {}, commit(A) again, ask(A) {} (counter {})",
        label(&v1),
        label(&v2),
        rep.store_mismatch
    );
    for (tag, v) in [("ask about B", &v1), ("ask about A after re-committing A", &v2)] {
        assert!(
            matches!(v, Verdict::Uncertified(u) if u.why == UncertifiedWhy::StoreIdentity),
            "{tag}: the monitor has been shown two histories and must stay refused: {v:?}"
        );
    }
    assert_eq!(
        rep.store_mismatch,
        3,
        "one commit-bound ask, one latched ask, one latched commit — all counted"
    );

    // The refusal is a property of this (policy, store-A, store-B) history, not of one `Monitor`'s
    // memory: a fresh monitor over the same stores answers correctly on both.
    let mut fresh = Monitor::new(&l);
    fresh.commit(&l, &a, &mut rep);
    let v3 = ask(&mut fresh, &l, &a, &mut rep);
    assert!(
        matches!(v3, Verdict::Deny(_)),
        "a monitor that only ever saw store A still denies, correctly: {v3:?}"
    );
}

// -------------------------------------------------------------------- the controls ----

/// An ask binds the store when nothing was committed: a cold monitor asked about a store answers that
/// store, with no identity refusal. The second store on the same monitor is then refused — the bind is
/// the first contact, not the `commit`.
#[test]
fn an_ask_binds_the_store_when_nothing_was_committed() {
    let l = loaded();
    let b = store_with(0, 32);
    let mut mon = Monitor::new(&l);
    let mut rep = Report::default();
    let v = ask(&mut mon, &l, &b, &mut rep);
    println!("G-store-identity cold ask on an empty store -> {}", label(&v));
    assert!(
        matches!(v, Verdict::Allow),
        "an empty store holds nothing that matches: {v:?}"
    );
    assert_eq!(rep.store_mismatch, 0, "and nothing was refused");

    let a = store_with(4, 32);
    let v2 = ask(&mut mon, &l, &a, &mut rep);
    assert!(
        matches!(&v2, Verdict::Uncertified(u) if u.why == UncertifiedWhy::StoreIdentity),
        "the same monitor has now been shown two stores: {v2:?}"
    );
    assert_eq!(rep.store_mismatch, 1);
}

/// Retention is not a new store. `truncate_front` moves `revision` and `dropped`; the token does not
/// move, and the monitor keeps answering (through its existing, correct `Truncated` / rebuild path).
/// This control is what keeps the new check from swallowing the old one.
#[test]
fn retention_and_revision_movement_never_look_like_a_new_store() {
    let l = loaded();
    let mut a = store_with(4, 32);
    let mut mon = Monitor::new(&l);
    let mut rep = Report::default();
    mon.commit(&l, &a, &mut rep);
    let rev_before = a.revision();
    let id_before = a.store_id();
    a.truncate_front(2);
    assert_ne!(a.revision(), rev_before, "panic-ok: retention moved the revision");
    mon.commit(&l, &a, &mut rep);
    let v = ask(&mut mon, &l, &a, &mut rep);
    println!(
        "G-store-identity retention control: revision {rev_before} -> {}, store {} unchanged -> {} / \
         class {:?} (counter {})",
        a.revision(),
        a.store_id(),
        label(&v),
        match &v {
            Verdict::Uncertified(u) => u.why,
            _ => UncertifiedWhy::Truncated,
        },
        rep.store_mismatch
    );
    assert_eq!(a.store_id(), id_before, "the token identifies the store, not its contents");
    assert!(
        !matches!(&v, Verdict::Uncertified(u) if u.why == UncertifiedWhy::StoreIdentity),
        "a trimmed store is the same store, and the refusal here must be the pre-existing coverage one: {v:?}"
    );
    assert_eq!(rep.store_mismatch, 0, "and the identity counter stays at zero");
    assert!(
        matches!(&v, Verdict::Uncertified(u) if u.why == UncertifiedWhy::Truncated),
        "the pre-existing coverage path still owns this case: the answer is `Truncated`, not a new          identity class: {v:?}"
    );
}

/// A clone is the same history lineage, deliberately: `Store: Clone` copies the token, because what the
/// carriers depend on is the history they were folded from, and a clone carries exactly that. A store
/// minted separately never shares the token. Pinned here so the behaviour is a decision on the record,
/// not a consequence of `#[derive(Clone)]`.
#[test]
fn a_cloned_store_is_the_same_history_lineage() {
    let l = loaded();
    let a = store_with(3, 32);
    let clone = a.clone();
    let other = store_with(3, 32);
    assert_eq!(a.store_id(), clone.store_id(), "a clone keeps the lineage");
    assert_ne!(a.store_id(), other.store_id(), "a separately minted store never shares it");
    let mut mon = Monitor::new(&l);
    let mut rep = Report::default();
    mon.commit(&l, &a, &mut rep);
    let v = ask(&mut mon, &l, &clone, &mut rep);
    println!(
        "G-store-identity clone control: store {} asked of its own clone {} -> {}",
        a.store_id(),
        clone.store_id(),
        label(&v)
    );
    assert!(
        matches!(v, Verdict::Deny(_)),
        "the clone holds the history the carriers were built from: {v:?}"
    );
    assert_eq!(rep.store_mismatch, 0);
}

/// The stateless `decide` caches nothing, so it has no store to be wrong about: the same call answers
/// either store, with no refusal and no counter. This is the arm that says what the check is *about* —
/// a cache's key — and not a tax on every entry point.
#[test]
fn the_stateless_decide_path_needs_no_store_token() {
    let l = loaded();
    let a = store_with(4, 32);
    let b = store_with(0, 32);
    let mut rep = Report::default();
    let cand = candidate();
    let rule = l.rule("deny_hot").expect("panic-ok: the fixture rule is loaded");
    let va = decide_stateless(rule, &l, &a, &cand, 1 << 20, &mut rep);
    let vb = decide_stateless(rule, &l, &b, &cand, 1 << 20, &mut rep);
    println!(
        "G-store-identity stateless decide: store A {} -> {}, store B {} -> {}",
        a.store_id(),
        label(&va),
        b.store_id(),
        label(&vb)
    );
    assert!(matches!(va, Verdict::Deny(_)), "A holds the matches: {va:?}");
    assert!(matches!(vb, Verdict::Allow), "B holds nothing: {vb:?}");
    assert_eq!(rep.store_mismatch, 0, "nothing was refused, because nothing was cached");
}

/// The refusal is not a tax on the ordinary shape: one monitor, one store, many commits and asks — the
/// counter never moves and the verdicts are the ones the store supports. With the mutant off this is
/// the shipped path; if it ever starts refusing, the check has outgrown its premise.
#[test]
fn one_monitor_and_one_store_are_never_refused() {
    let l = loaded();
    let mut st = store_with(1, 32);
    let mut mon = Monitor::new(&l);
    let mut rep = Report::default();
    let mut answers = 0usize;
    for round in 0..6 {
        for _ in 0..2 {
            let ev = schema()
                .build_event("e", &[("who", Value::Int(7)), ("n", Value::Int(1))])
                .expect("panic-ok: fixture event");
            st.append(&schema(), &ev).expect("panic-ok: fixture append");
        }
        mon.commit(&l, &st, &mut rep);
        let v = ask(&mut mon, &l, &st, &mut rep);
        assert!(
            matches!(v, Verdict::Deny(_)),
            "round {round}: the store holds matching events, the rule denies: {v:?}"
        );
        answers += 1;
    }
    println!(
        "G-store-identity single-store control: {answers} asks over 6 commits, counter {}",
        rep.store_mismatch
    );
    assert_eq!(rep.store_mismatch, 0);
    assert_ne!(st.revision(), 0, "and the run was not a no-op: the revision moved");
    assert_ne!(NO_STORE, st.store_id(), "every real store carries a token");
}
