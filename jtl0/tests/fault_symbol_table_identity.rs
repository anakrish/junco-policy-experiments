// Copyright (c) Microsoft Corporation.
// Licensed under the MIT License.

//! Gate: text identity is `(id, table)`, and the engine refuses to answer a question that spans two
//! tables.
//!
//! **The defect (class D1 — identity).** `Value::Text(Symbol)` *is* the identity of a
//! text value: `Value`'s `Eq` is what `guard::apply_cmp` runs for `==` / `!=`, `partition::key_cmp`
//! is key identity, feed routing and carrier lookup, and every denial payload names the coordinate by
//! that id. `Symbol` used to be a bare `pub u32`, and every `TextIntern` numbers its ids from 0, so
//! two tables mint the same id for different spellings and **nothing anywhere noticed**. Measured on
//! this tree before the fix (scratch probe):
//!
//! | arm | policy "bob" | event "alice" | verdict |
//! |---|---|---|---|
//! | one table for policy and events (control) | `Symbol(0)` | `Symbol(1)` | `Allow` — correct |
//! | policy literals in pool P2, event values in pool P1 | `Symbol(0)` | `Symbol(0)` | **`Deny`**, witness `[0,1,2,3]`, reason `candidate e{who:text#0, n:9}` |
//! | same, rule `partitioned by: who` | `Symbol(0)` | `Symbol(0)` | **`Deny`**, witness `[3]`, `key_commits = 4` — "4 matches" read out of another subject's carrier state |
//!
//! The reachable paths are the boring ones: a policy reload re-interns its literals while the retained
//! values keep the old ids (every `Sort::Text` key silently re-keys), several policies or several
//! workers against one store, and — since the field was `pub` — a caller hand-building `Symbol(n)`.
//!
//! **What enforces it now.**
//!
//! * `Symbol { id, table }` with **private** fields and no constructor outside `TextIntern`
//!   (`value.rs`). A public id would leave the finding open: `Symbol { id: 0, table: 0 }` reproduces it
//!   verbatim, which is why there is no `Symbol::foreign` either. This is D1's rule, and the token
//!   therefore participates in equality *transitively*: two policies whose literals came from
//!   different tables are not the same policy, because they cannot be driven against the same store.
//! * `load` records the policy's table (`LoadedPolicy::text_table`) and refuses the one shape it can
//!   see from the inside: one policy holding literals from two tables
//!   (`RefusalKind::MixedLiteralTextTables`).
//! * `Store` records the table its retained text values came from, and a second table if the host
//!   mixes them. **Recorded, never screened at append**: at append the policy is not in scope, so
//!   there is nothing to call foreign *relative to*.
//! * The ask refuses: `UncertifiedWhy::TextTableIdentity`, naming both tables and the remedy, counted
//!   by `Report::text_table_mismatch`. Refused rather than answered, because both wrong answers are
//!   reachable from a cross-table comparison — the false deny when a foreign id happens to equal a
//!   literal, and the false allow when a rule's real literal quietly stops matching. Fixing a wrong
//!   deny by shipping a wrong allow is not a fix.
//! * Disclosure stops lying: `TextIntern::text` answers `Option`, and a renderer that does not own the
//!   symbol prints `text#<id>@<table>` instead of whatever spelling that id happened to mean **here**.
//!   (Before, `render_policy` printed another table's spelling — that is how the false `Deny` above
//!   read as if this table had authored the value. `g11` and `g14` were only passing because two pools
//!   happened to number the same alphabet the same way; they now use `gen::corpus_with_table`.)
//!
//! **The store↔policy half is a latch at the monitor's first `commit`, not a load refusal, and that is
//! a fact about a signature:** `load(&Policy, &Caps, horizon)` has no store in scope, so it cannot
//! compare the two. A later commit that happens to match does not clear the latch — one monitor must
//! not launder a mismatch it was already shown.
//!
//! **Mutation control: `fault-symbol-table-ignored`** puts the bare-id semantics back — `key_cmp` and
//! `apply_cmp` compare ids alone, the store notices nothing, `load` stops refusing the mixed-literal
//! shape, and the ask stops refusing cross-table questions. `Symbol` still carries the table (the
//! fields are private; the shape cannot go back), so the arms below reproduce the original measurements
//! verbatim. Arms that depend on the refusal go red; the control arms stay green by design.
//!
//! Run: `cargo test --release --test fault_symbol_table_identity`
//! Red demo: `cargo test --release --features fault-symbol-table-ignored --test fault_symbol_table_identity`
//!
//! **And the clone half (its own section at the end of this file).** `TextIntern` derived
//! `Clone` and the copy kept the table token while minting continued independently, so the table-token guards
//! above — all of which compare tokens — could not see the fork at all. Red demo for that section:
//! `cargo test --release --features fault-text-table-clone-aliased --test fault_symbol_table_identity`
//! (four arms red — `two_clones_of_one_pool_never_claim_one_identity`,
//! `a_policy_parsed_in_a_clone_of_the_stores_pool_is_refused_not_answered`,
//! `a_policy_holding_literals_from_a_pool_and_its_clone_is_refused_at_load`, and
//! `cloning_disturbs_nothing_the_original_had_minted`, which pins what a clone does and does not
//! inherit — and every arm above this section green, including the one-table control). The
//! token-counter boundary that sits next to it — the old `fetch_add` that wrapped and re-used a live
//! token after 2^32 pools — is armed in `src/value.rs` and reddens under
//! `fault-text-table-token-wrapping`.

use jtl0::admit::{load, Caps, Mode, Policy, Refusal, RefusalKind, Rule};
use jtl0::eval::{Monitor, UncertifiedWhy, Verdict};
use jtl0::guard::{g_cmp, g_field, g_lit, CmpOp};
use jtl0::pattern;
use jtl0::render::render_policy;
use jtl0::report::Report;
use jtl0::store::Store;
use jtl0::value::{Event, NO_TABLE, Schema, Sort, TextIntern, Value};

const FIELDS: &[(&str, Sort)] = &[("who", Sort::Text), ("n", Sort::Int)];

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

/// `deny_bob`: forbid on `e` where `who == "bob"`. Built with its literal minted by `literals`, so the
/// caller's choice of table is the experiment.
fn policy_literal_bob(literals: &mut TextIntern, keyed: bool) -> Policy {
    let bob = literals
        .intern("bob")
        .expect("panic-ok: one literal in a fixture pool");
    let mut p = Policy::new(schema());
    let g = p.add_guard("bob", g_cmp(g_field("who"), CmpOp::Eq, g_lit(Value::Text(bob))));
    let tail = if keyed {
        Rule::new("deny_bob", Mode::Forbid, pattern::past(1, 4, g)).partitioned(&["who"], &[])
    } else {
        Rule::new("deny_bob", Mode::Forbid, pattern::past(1, 4, g))
    };
    p.add_rule(tail.on_kind(0));
    p
}

/// Four `alice` events and nothing else — the trace the original probe used, so a match can only come from an
/// alias. The values are minted by `values`.
fn alice_store(values: &mut TextIntern, horizon: usize) -> Store {
    let sch = schema();
    let alice = values
        .candidate("alice")
        .expect_alike_text("a fixture pool has room for one spelling");
    let mut st = Store::new(horizon);
    for _ in 0..4 {
        let ev = sch
            .build_event("e", &[("who", alice.clone()), ("n", Value::Int(1))])
            .expect("panic-ok: fixture event over a constant schema");
        st.append(&sch, &ev).expect("panic-ok: fixture append");
    }
    st
}

/// `candidate("x")` is always a `Value::Text` while the pool has room; this keeps that assumption named
/// instead of silently comparing a bypassed value in a table-identity test.
trait ExpectAlikeText {
    fn expect_alike_text(self, why: &str) -> Value;
}
impl ExpectAlikeText for Value {
    fn expect_alike_text(self, why: &str) -> Value {
        assert!(matches!(self, Value::Text(_)), "panic-ok: {why}: {self:?}");
        self
    }
}

fn candidate(values: &mut TextIntern, spelling: &str) -> Event {
    Event::new(0, vec![values.candidate(spelling), Value::Int(9)])
}

fn label(v: &Verdict) -> &'static str {
    match v {
        Verdict::Allow => "allow",
        Verdict::Deny(_) => "deny",
        Verdict::Uncertified(_) => "uncertified",
    }
}

// ------------------------------------------------------------ the controls ----

/// The control, so the refusal is known not to be a tax on text in general: one table behind the
/// policy, the store and the candidate answers the alias fixture correctly, and both sides publish the
/// table they are speaking.
#[test]
fn one_table_behind_policy_and_store_answers_normally() {
    let mut pool = TextIntern::new();
    let p = policy_literal_bob(&mut pool, false);
    let out = load(&p, &caps(), 32);
    assert!(out.accepted(), "panic-ok: fixture: {:?}", out.refusals);
    let l = out.loaded;
    let mut st = alice_store(&mut pool, 32);

    let mut mon = Monitor::new(&l);
    let mut rep = Report::default();
    mon.commit(&l, &st, &mut rep);
    let v = mon.decide(&l, &st, "deny_bob", &mut candidate(&mut pool, "alice"), 1 << 20, &mut rep);
    println!("G-symbol-identity control: table {} -> {}", pool.table_id(), label(&v));
    assert!(matches!(v, Verdict::Allow), "`alice` is not `bob`: {v:?}");
    assert_eq!(rep.text_table_mismatch, 0, "the control must not touch the counter");
}

/// The recording the refusals are built on, in one arm so the behavioural control above stays a control:
/// `load` records the table its own literals came from, and the store records the table (and a second
/// table, if the host mixes them) of the values it retains. **Recorded, never screened at append** — at
/// append there is no policy in scope to be foreign relative to, so the judgement belongs to the ask,
/// which has both sides in hand. Under `fault-symbol-table-ignored` this arm goes red:
/// nothing is recorded, which is how the original arms could happen at all.
#[test]
fn each_side_records_which_text_table_it_is_speaking() {
    let mut pool = TextIntern::new();
    let p = policy_literal_bob(&mut pool, false);
    let out = load(&p, &caps(), 32);
    assert!(out.accepted(), "panic-ok: fixture: {:?}", out.refusals);
    assert_eq!(
        out.loaded.text_table,
        Some(pool.table_id()),
        "the load records the table its own literals came from, so the ask can compare it once"
    );

    let mut st = alice_store(&mut pool, 32);
    assert_eq!(st.text_table(), pool.table_id(), "the store records the same table");
    assert_eq!(st.text_table_second(), NO_TABLE, "and reports no second table");

    // And a policy with no text literal records nothing, rather than inventing a table.
    let mut sch = Schema::new();
    sch.add_kind("i", &[("n", Sort::Int)])
        .expect("panic-ok: fixture kind");
    let mut p2 = Policy::new(sch);
    let hot = p2.add_guard("hot", g_cmp(g_field("n"), CmpOp::Eq, g_lit(Value::Int(1))));
    p2.add_rule(Rule::new("deny_hot", Mode::Forbid, pattern::past(1, 1, hot)).on_kind(0));
    let out2 = load(&p2, &caps(), 32);
    assert!(out2.accepted(), "panic-ok: fixture: {:?}", out2.refusals);
    assert_eq!(out2.loaded.text_table, None, "no text literal, so no table to record");
    println!(
        "G-symbol-identity recording: policy table {:?}, store table {}, second {}",
        out.loaded.text_table,
        st.text_table(),
        st.text_table_second()
    );
}

/// A policy, a store and a candidate that never involve text in the same question are not held hostage
/// by the check: the guard is on `n`, the store holds an int-keyed history, and the refusal only fires
/// when text identity is actually in play.
#[test]
fn a_policy_that_never_compares_text_is_not_held_hostage() {
    let mut sch = Schema::new();
    sch.add_kind("i", &[("n", Sort::Int)])
        .expect("panic-ok: fixture kind");
    let mut p = Policy::new(sch.clone());
    let hot = p.add_guard("hot", g_cmp(g_field("n"), CmpOp::Eq, g_lit(Value::Int(1))));
    p.add_rule(Rule::new("deny_hot", Mode::Forbid, pattern::past(1, 1, hot)).on_kind(0));
    let out = load(&p, &caps(), 32);
    assert!(out.accepted(), "panic-ok: fixture: {:?}", out.refusals);
    let l = out.loaded;
    assert_eq!(l.text_table, None, "no text literal, so no table to compare");

    let mut st = Store::new(8);
    let ev = sch
        .build_event("i", &[("n", Value::Int(1))])
        .expect("panic-ok: fixture event");
    st.append(&sch, &ev).expect("panic-ok: fixture append");
    assert_eq!(st.text_table(), NO_TABLE, "no text value, so no table recorded");

    let mut mon = Monitor::new(&l);
    let mut rep = Report::default();
    mon.commit(&l, &st, &mut rep);
    let cand = Event::new(0, vec![Value::Int(1)]);
    let v = mon.decide(&l, &st, "deny_hot", &cand, 1 << 20, &mut rep);
    println!("G-symbol-identity no-text control: {}", label(&v));
    assert!(matches!(v, Verdict::Deny(_)), "the rule still fires: {v:?}");
    assert_eq!(rep.text_table_mismatch, 0);
}

// ------------------------------------------------------- the finding's arms ----

/// The original second arm. Before this gate: **`Deny`** on an `alice`-only trace, with witness
/// `[0,1,2,3]` and a reason rendering `candidate e{who:text#0, n:9}` — a denial of a rule whose literal
/// that value never matched. Now: refused, counted, and the refusal names both tables so the caller
/// knows which side to fix.
#[test]
fn a_question_spanning_two_tables_is_uncertified_not_denied_and_not_allowed() {
    let mut policy_pool = TextIntern::new();
    let p = policy_literal_bob(&mut policy_pool, false);
    let out = load(&p, &caps(), 32);
    assert!(out.accepted(), "panic-ok: fixture: {:?}", out.refusals);
    let l = out.loaded;

    let mut event_pool = TextIntern::new();
    let mut st = alice_store(&mut event_pool, 32);
    assert_ne!(
        l.text_table,
        Some(st.text_table()),
        "the two sides are speaking different tables, which is the point of the arm"
    );

    let mut mon = Monitor::new(&l);
    let mut rep = Report::default();
    mon.commit(&l, &st, &mut rep);
    let v = mon.decide(
        &l,
        &st,
        "deny_bob",
        &mut candidate(&mut event_pool, "alice"),
        1 << 20,
        &mut rep,
    );
    println!(
        "G-symbol-identity split pool: policy table {:?}, store table {} -> {}",
        l.text_table,
        st.text_table(),
        label(&v)
    );
    let u = match &v {
        Verdict::Uncertified(u) => u,
        other => panic!(
            "a cross-table question must be refused, and it returned {} — the false-deny shape of \
             the text-table identity bug is back",
            label(other)
        ),
    };
    assert_eq!(u.why, UncertifiedWhy::TextTableIdentity, "the reason class: {u:?}");
    assert_eq!(u.rule_id, "deny_bob");
    let both = format!("{} {} {}", u.measured, u.note, u.cap);
    assert!(
        both.contains(&format!("{}", l.text_table.unwrap()))
            && both.contains(&format!("{}", st.text_table())),
        "the refusal must name both table ids or the caller cannot tell which side to fix: {both}"
    );
    assert!(
        u.note.contains("TextIntern") && u.note.contains("reload"),
        "the note must give the remedy (one table, or reload against the store's table): {}",
        u.note
    );
    assert!(u.cap.contains("one text table"), "the cap names the law: {}", u.cap);
    assert_eq!(rep.text_table_mismatch, 1, "and the ask is counted, not just described");
}

/// The original third arm: the same collision on a rule partitioned `by: who`, where the denial's
/// "4-position window held 4 matches" was read out of **another subject's** carrier state
/// (`key_commits = 4`). The keyed path gets the same answer as the unpartitioned one.
#[test]
fn a_partitioned_rule_cannot_count_another_subjects_carrier() {
    let mut policy_pool = TextIntern::new();
    let p = policy_literal_bob(&mut policy_pool, true);
    let out = load(&p, &caps(), 32);
    assert!(out.accepted(), "panic-ok: fixture: {:?}", out.refusals);
    let l = out.loaded;

    let mut event_pool = TextIntern::new();
    let mut st = alice_store(&mut event_pool, 32);
    let mut mon = Monitor::new(&l);
    let mut rep = Report::default();
    mon.commit(&l, &st, &mut rep);
    let before = rep.key_commits;
    let v = mon.decide(
        &l,
        &st,
        "deny_bob",
        &mut candidate(&mut event_pool, "alice"),
        1 << 20,
        &mut rep,
    );
    println!(
        "G-symbol-identity keyed split: key_commits={before} -> {}",
        label(&v)
    );
    match &v {
        Verdict::Uncertified(u) => assert_eq!(u.why, UncertifiedWhy::TextTableIdentity),
        other => panic!(
            "a keyed cross-table question must be refused; it returned {} after committing {before} \
             key carriers — the count came from another subject's state",
            label(other)
        ),
    }
    assert_eq!(rep.text_table_mismatch, 1);
}

/// The scenario the finding calls production-real: **a policy reload**. The store's retained values
/// keep the old table's ids; the re-parsed policy's literals are minted by a new one. The mismatch is
/// noticed at the first `commit` (there is no store at `load` — `load(&Policy, &Caps, horizon)` — which
/// is why this is a latch and not a load refusal), and every later ask over that pairing is refused.
#[test]
fn a_reloaded_policy_over_an_old_store_is_latched_at_the_first_commit() {
    let mut store_pool = TextIntern::new();
    let st = alice_store(&mut store_pool, 32);

    // "Reload": same policy text, a fresh table for its literals.
    let mut reloaded = TextIntern::new();
    let p = policy_literal_bob(&mut reloaded, false);
    let out = load(&p, &caps(), 32);
    assert!(
        out.accepted(),
        "panic-ok: load cannot see the store, so it cannot refuse this pairing: {:?}",
        out.refusals
    );
    let l = out.loaded;

    let mut mon = Monitor::new(&l);
    let mut rep = Report::default();
    mon.commit(&l, &st, &mut rep);
    let mut ask_pool = TextIntern::new();
    ask_pool.intern("alice"); // same table as the store's values, by construction of the arm below
    let v1 = mon.decide(&l, &st, "deny_bob", &mut candidate(&mut ask_pool, "alice"), 1 << 20, &mut rep);
    let v2 = mon.decide(&l, &st, "deny_bob", &mut candidate(&mut ask_pool, "alice"), 1 << 20, &mut rep);
    println!(
        "G-symbol-identity reload: first ask {}, second ask {} (counter {})",
        label(&v1),
        label(&v2),
        rep.text_table_mismatch
    );
    for (tag, v) in [("first", &v1), ("second", &v2)] {
        match v {
            Verdict::Uncertified(u) => assert_eq!(
                u.why,
                UncertifiedWhy::TextTableIdentity,
                "{tag}: the latch must keep refusing: {u:?}"
            ),
            other => panic!("{tag}: a reloaded policy over old values returned {}", label(other)),
        }
    }
    assert_eq!(
        rep.text_table_mismatch, 2,
        "every refused ask counts; a latch that answers once and then quietly allows is the false allow"
    );

    // And the answer is not monitor state that a fresh monitor would lose.
    let mut mon2 = Monitor::new(&l);
    let mut rep2 = Report::default();
    let v3 = mon2.decide(&l, &st, "deny_bob", &mut candidate(&mut ask_pool, "alice"), 1 << 20, &mut rep2);
    assert!(
        matches!(&v3, Verdict::Uncertified(u) if u.why == UncertifiedWhy::TextTableIdentity),
        "a monitor that has never committed still refuses the cross-table ask: {v3:?}"
    );
}

/// The per-worker / per-connection shape: one store whose values were minted by two tables. Nothing
/// can repair that after the fact — the retained values were minted by both — so the store reports the
/// second table and the asks over it are refused.
#[test]
fn a_store_that_mixes_two_tables_stops_answering_text_questions() {
    let mut one = TextIntern::new();
    let mut two = TextIntern::new();
    let sch = schema();
    let mut st = Store::new(8);
    for (pool, spelling) in [(&mut one, "alice"), (&mut two, "bob")] {
        let who = pool.candidate(spelling);
        let ev = sch
            .build_event("e", &[("who", who), ("n", Value::Int(1))])
            .expect("panic-ok: fixture event");
        st.append(&sch, &ev).expect("panic-ok: fixture append");
    }
    assert_eq!(st.text_table(), one.table_id(), "the first table seen");
    assert_eq!(
        st.text_table_second(),
        two.table_id(),
        "and the second one, recorded at append and refused at the ask"
    );

    let mut policy_pool = TextIntern::new();
    let p = policy_literal_bob(&mut policy_pool, false);
    let out = load(&p, &caps(), 32);
    assert!(out.accepted(), "panic-ok: fixture: {:?}", out.refusals);
    let l = out.loaded;
    let mut mon = Monitor::new(&l);
    let mut rep = Report::default();
    mon.commit(&l, &st, &mut rep);
    let mut ask = TextIntern::new();
    let v = mon.decide(&l, &st, "deny_bob", &mut candidate(&mut ask, "bob"), 1 << 20, &mut rep);
    println!(
        "G-symbol-identity mixed store: tables {} and {} -> {}",
        st.text_table(),
        st.text_table_second(),
        label(&v)
    );
    assert!(
        matches!(&v, Verdict::Uncertified(u) if u.why == UncertifiedWhy::TextTableIdentity),
        "a store holding two tables cannot support a text comparison: {v:?}"
    );
    assert_eq!(rep.text_table_mismatch, 1);
}

// ---------------------------------------------------- the load-side half ----

/// The half `load` can see on its own: **one policy whose literals come from two tables**. Nothing
/// about the store is needed to know that is undrivable — one guard's `==` compares one table's ids and
/// another's compares a different table's, so every ask would be refused. Refused at load, per-collision,
/// with the tables named.
#[test]
fn one_policy_holding_literals_from_two_tables_is_refused_at_load() {
    let mut pool_a = TextIntern::new();
    let mut pool_b = TextIntern::new();
    let bob = pool_a
        .intern("bob")
        .expect("panic-ok: one literal in a fixture pool");
    let carol = pool_b
        .intern("carol")
        .expect("panic-ok: one literal in a fixture pool");

    let mut p = Policy::new(schema());
    let g1 = p.add_guard("bobs", g_cmp(g_field("who"), CmpOp::Eq, g_lit(Value::Text(bob))));
    let g2 = p.add_guard("carols", g_cmp(g_field("who"), CmpOp::Eq, g_lit(Value::Text(carol))));
    p.add_rule(Rule::new("bobs_rule", Mode::Forbid, pattern::past(1, 2, g1)).on_kind(0));
    p.add_rule(Rule::new("carols_rule", Mode::Forbid, pattern::past(1, 3, g2)).on_kind(0));
    let out = load(&p, &caps(), 32);
    assert!(!out.accepted(), "a policy spanning two tables must not load");
    let r = out
        .refusals
        .iter()
        .find(|r| r.kind == RefusalKind::MixedLiteralTextTables)
        .expect("panic-ok: the refusal's payload is asserted below; a missing one is the finding");
    assert_eq!(r.rule_id, "<policy>", "a policy-level refusal, like TooManyRules");
    assert!(
        r.measured.contains(&format!("table {} (1 literal(s))", pool_a.table_id()))
            && r.measured.contains(&format!("table {} (1 literal(s))", pool_b.table_id())),
        "the payload has to name both tables and how many literals each minted: {}",
        r.measured
    );
    assert!(!r.cap.is_empty() && !r.note.is_empty(), "cap and note are never empty: {r:?}");
    assert!(r.note.contains("one `TextIntern`"), "the note names the remedy: {}", r.note);
    assert_eq!(
        out.loaded.rules.len(),
        2,
        "rules are not dropped to make an undrivable policy fit; `accepted()` is the signal"
    );
    println!("G-symbol-identity load refusal: {}", r.measured);
}

// --------------------------------------------------------- the disclosure ----

/// The disclosure half of the finding: the false `Deny` above printed `candidate e{who:text#0}` from
/// the **policy's** table while the value came from another one. A table may not spell out a symbol it
/// did not mint, and it may not index its own table by a foreign id and print what it finds there.
#[test]
fn a_table_prints_no_spelling_a_symbol_did_not_mint() {
    let mut own = TextIntern::new();
    let mut foreign = TextIntern::new();
    let mine = own.intern("alice").expect("panic-ok: fixture literal");
    // The spelling under test is one `own` has never seen, so if the renderer leaks it, the arm can see.
    let theirs = foreign.intern("carol").expect("panic-ok: fixture literal");
    assert_eq!(mine.id(), theirs.id(), "both tables mint their first id as 0");
    assert_ne!(mine, theirs, "and are still not the same identity");
    assert_eq!(own.text(mine), Some("alice"), "a table knows its own symbols");
    assert_eq!(
        own.text(theirs),
        None,
        "and must report that a foreign one is not its spelling, not index its table by a foreign id"
    );

    // A policy built in one table, rendered through another: the honest rendering names both numbers.
    let mut p = Policy::new(schema());
    let g = p.add_guard("g0", g_cmp(g_field("who"), CmpOp::Eq, g_lit(Value::Text(theirs))));
    p.add_rule(Rule::new("r", Mode::Forbid, pattern::prev(1, g)).on_kind(0));
    let text = render_policy(&p, &own);
    println!("G-symbol-identity disclosure: {}", text.replace('\n', " | "));
    assert!(
        text.contains(&format!("text#{}@{}", theirs.id(), theirs.table())),
        "a symbol this table did not mint renders as (id, table), never as a spelling: {text}"
    );
    assert!(
        !text.contains("carol"),
        "and specifically not as the spelling this table never minted: {text}"
    );
    // Through the table that does own it, the spelling is printed and the marker is not.
    let honest = render_policy(&p, &foreign);
    assert!(honest.contains("\"carol\""), "the minting table prints the spelling: {honest}");
    assert!(!honest.contains('@'), "and no marker where the identity is owned: {honest}");
}

// ------------------------------------------------------- the clone arms ----
//
// **The defect.** `TextIntern` derived `Clone`, and the derived copy kept `table_id`
// while each copy went on numbering its own ids from the entries it copied. So two live pools claimed
// **one** token, which is the cross-table alias reproduced by a language derive: `base.intern("shared")`, then
// `a = base.clone()` and `b = base.clone()`, and `a.intern("alice")` / `b.intern("bob")` both return
// `Symbol { id: 1, table: T }`. They compare equal, `Value::Text` compares equal through them, and
// `a.text(b's symbol)` answers `"alice"` — a spelling `a` never authored, printed as if it had. Every
// table-identity guard compares table tokens, so all of them pass: the load check, the store's recording, and
// the ask's refusal all see one table, because one table is exactly what the two pools claim to be.
//
// The reachable path is **reload**. Clone the store's pool, parse the new
// policy into the clone, let ingest keep interning into the original, and new literals collide with
// new event text — the original false `Deny`, back on a tree that had already fixed the cross-table alias.
//
// **What enforces it now:** `Clone` is hand-written and mints a **fresh** token (rule 4 of the
// `value.rs` ruling): a clone is a new table, inheriting the cap configuration and nothing else. A
// symbol never resolves, compares equal, or renders across the two — in either direction — and
// everything minted before the clone stays valid in the pool that minted it, which is what makes this
// a fix and not a break. `fault-text-table-clone-aliased` puts the derive back verbatim, and four arms
// in this section go red under it: the two behavioural ones above (the identity collision, and the
// reload path that denied over a colliding id), the load-side one (the two tables look like one), and
// `cloning_disturbs_nothing_the_original_had_minted`, which is the arm that pins the *shape* of a
// clone — caps inherited, contents not — so the derive cannot come back through the door the other
// three watch. Every arm above this section stays green under it, including the one-table control,
// which is what shows the section measures the token and not the fixture.

/// Append one `e` event whose `who` is `spelling`, interned by `values` at this point in the arm.
/// Split out because what collides in the arms below is an id minted **after** the fork on each side,
/// so the order of interning is the experiment.
fn append_who(st: &mut Store, values: &mut TextIntern, spelling: &str) {
    let sch = schema();
    let who = values.candidate(spelling);
    let ev = sch
        .build_event("e", &[("who", who), ("n", Value::Int(1))])
        .expect("panic-ok: fixture event over a constant schema");
    st.append(&sch, &ev).expect("panic-ok: fixture append");
}

/// The hole as originally reproduced, at the pool level, both directions.
///
/// Before the fix: `a.intern("alice")` and `b.intern("bob")` were the *same* identity — one id, one
/// token — and `a.text(b's symbol)` answered `"alice"`. Now: three pools, three tokens, nothing
/// resolving across any pair of them, and the pre-clone symbol still resolving where it was minted.
#[test]
fn two_clones_of_one_pool_never_claim_one_identity() {
    let mut base = TextIntern::new();
    let shared = base
        .intern("shared")
        .expect("panic-ok: one entry in a fresh pool");

    let mut a = base.clone();
    let mut b = base.clone();
    assert_ne!(a.table_id(), base.table_id(), "a clone is a new table");
    assert_ne!(b.table_id(), base.table_id(), "and so is the second clone");
    assert_ne!(a.table_id(), b.table_id(), "so the two clones are not each other's table either");

    // The collision the derive produced: both pools number their next entry from the entries they
    // copied, so the ids match. Only the token can tell them apart, and now it does.
    let alice = a.candidate("alice");
    let bob = b.candidate("bob");
    let (Value::Text(alice_sym), Value::Text(bob_sym)) = (&alice, &bob) else {
        panic!("panic-ok: a fixture pool has room for one spelling each: {alice:?} / {bob:?}");
    };
    println!(
        "G-clone-identity: base table {}, clones {} and {}; alice {:?} / bob {:?}",
        base.table_id(),
        a.table_id(),
        b.table_id(),
        alice_sym,
        bob_sym
    );
    assert_ne!(alice, bob, "\"alice\" in one table is not \"bob\" in another, whatever the ids do");

    // Disclosure, both directions: neither pool spells out a symbol the other minted.
    assert_eq!(a.text(*bob_sym), None, "a's table never minted `bob`");
    assert_eq!(b.text(*alice_sym), None, "and b's never minted `alice`");

    // The pre-clone symbol: still exactly itself in the pool that minted it, and foreign to the
    // clones, which hold nothing but their caps.
    assert_eq!(base.text(shared), Some("shared"), "cloning orphans nothing in the pool that minted it");
    assert_eq!(a.text(shared), None, "a clone resolves no symbol its parent minted");
    assert_eq!(a.lookup("shared"), None, "and it did not inherit the spelling, only the caps");
    let a_next = a.len() as u32; // the clone's own numbering, from its own entries
    assert_eq!(
        a.intern("shared").map(|s| (s.id(), s.table())),
        Some((a_next, a.table_id())),
        "so its numbering is its own, under its own token"
    );
    assert_ne!(
        a.intern("shared"),
        Some(shared),
        "same spelling, two tables, two identities — which is why the engine refuses to answer across them"
    );
}

/// The end-to-end form, which is the one that produces a verdict: **reload into a clone**. The store
/// interns `alice`, the host clones the pool to parse the reloaded policy into, ingest keeps
/// interning into the original (`carol`), and the policy's own literal is `bob`. Under the derive,
/// `bob` and `carol` were one identity and this trace denied.
#[test]
fn a_policy_parsed_in_a_clone_of_the_stores_pool_is_refused_not_answered() {
    let mut store_pool = TextIntern::new();
    let mut st = Store::new(32);
    append_who(&mut st, &mut store_pool, "alice");

    // The reload path the finding names: clone the pool, parse the reloaded policy into the clone...
    let mut clone = store_pool.clone();
    let p = policy_literal_bob(&mut clone, false);
    let out = load(&p, &caps(), 32);
    assert!(out.accepted(), "panic-ok: two tables, not a mixed policy: {:?}", out.refusals);
    let l = out.loaded;

    // ...while ingest keeps interning into the original. `carol` is the entry that took the same id as
    // the policy's `bob` when both pools held one token, and the same token is what hid it.
    append_who(&mut st, &mut store_pool, "carol");

    assert_ne!(
        l.text_table,
        Some(st.text_table()),
        "the policy speaks the clone's table and the store speaks the original's; if these are equal, \
         the two pools are claiming one token again, which is #26"
    );

    let mut mon = Monitor::new(&l);
    let mut rep = Report::default();
    mon.commit(&l, &st, &mut rep);
    let v = mon.decide(
        &l,
        &st,
        "deny_bob",
        &mut candidate(&mut store_pool, "alice"),
        1 << 20,
        &mut rep,
    );
    println!(
        "G-clone-identity reload: policy table {:?}, store table {} -> {}",
        l.text_table,
        st.text_table(),
        label(&v)
    );
    match &v {
        Verdict::Uncertified(u) => {
            assert_eq!(u.why, UncertifiedWhy::TextTableIdentity, "the reason class: {u:?}");
            assert!(
                format!("{} {} {}", u.measured, u.note, u.cap).contains(&format!("{}", clone.table_id())),
                "the refusal names the clone's table so the operator can see the fork: {}",
                u.measured
            );
        }
        other => panic!(
            "a policy parsed into a clone of the store's pool must be refused; it returned {} — \
             that is #26: two pools claiming one token, so nothing noticed the fork",
            label(other)
        ),
    }
    assert_eq!(rep.text_table_mismatch, 1, "and the refused ask is counted");
}

/// The load-side half of the same class: a policy whose literals come from a pool **and its clone**
/// is two tables, and `load` says so. Under the derive the two pools held one token, so this loaded
/// happily and every ask over it was answered from two numbering schemes at once.
#[test]
fn a_policy_holding_literals_from_a_pool_and_its_clone_is_refused_at_load() {
    let mut pool = TextIntern::new();
    let mut clone = pool.clone();
    let bob = pool
        .intern("bob")
        .expect("panic-ok: one literal in a fresh pool");
    let carol = clone
        .intern("carol")
        .expect("panic-ok: one literal in a fresh clone");
    assert_eq!(bob.id(), carol.id(), "both number their first entry as 0");
    assert_ne!(bob.table(), carol.table(), "and are two tables, which is the point");

    let mut p = Policy::new(schema());
    let g1 = p.add_guard("bobs", g_cmp(g_field("who"), CmpOp::Eq, g_lit(Value::Text(bob))));
    let g2 = p.add_guard("carols", g_cmp(g_field("who"), CmpOp::Eq, g_lit(Value::Text(carol))));
    p.add_rule(Rule::new("bobs_rule", Mode::Forbid, pattern::past(1, 2, g1)).on_kind(0));
    p.add_rule(Rule::new("carols_rule", Mode::Forbid, pattern::past(1, 3, g2)).on_kind(0));
    let out = load(&p, &caps(), 32);
    assert!(
        !out.accepted(),
        "a policy whose literals come from a pool and its clone spans two tables: {:?}",
        out.refusals.iter().map(|r| r.kind).collect::<Vec<_>>()
    );
    let r = out
        .refusals
        .iter()
        .find(|r| r.kind == RefusalKind::MixedLiteralTextTables)
        .expect("panic-ok: the refusal's payload is asserted below; a missing one is the finding");
    assert!(
        r.measured.contains(&format!("table {} (1 literal(s))", pool.table_id()))
            && r.measured.contains(&format!("table {} (1 literal(s))", clone.table_id())),
        "both tables named, the clone's included: {}",
        r.measured
    );
    println!("G-clone-identity load: {}", r.measured);
}

/// The control for the fix: cloning disturbs nothing that was already minted. A policy, a store and a
/// candidate all built in one pool answer normally, and the existence of a clone of that pool in
/// between changes no verdict, no id, and no table. This is the arm that says the clone fix is a refusal
/// rather than a break. It also pins the shape of a clone — caps in, contents out — which is why it is
/// red under `fault-text-table-clone-aliased` too, along with the three behavioural arms.
#[test]
fn cloning_disturbs_nothing_the_original_had_minted() {
    let mut pool = TextIntern::new();
    let p = policy_literal_bob(&mut pool, false);
    let out = load(&p, &caps(), 32);
    assert!(out.accepted(), "panic-ok: fixture: {:?}", out.refusals);

    let before = pool
        .lookup("bob")
        .expect("panic-ok: the policy minted its own literal");
    let clone = pool.clone();
    let after = pool
        .lookup("bob")
        .expect("panic-ok: a clone may not renumber the pool it came from");
    assert_eq!(before, after, "the original's ids and token are untouched by a clone");
    assert_eq!(pool.text(after), Some("bob"), "and still resolve, after the clone exists");
    assert_eq!(clone.len(), 0, "the clone starts empty: caps, not contents");
    assert_eq!(clone.max_entries(), pool.max_entries(), "and it carries the caps");
    assert_eq!(clone.max_bytes(), pool.max_bytes());

    let l = out.loaded;
    let st = alice_store(&mut pool, 32);
    let mut mon = Monitor::new(&l);
    let mut rep = Report::default();
    mon.commit(&l, &st, &mut rep);
    let v = mon.decide(&l, &st, "deny_bob", &mut candidate(&mut pool, "alice"), 1 << 20, &mut rep);
    println!(
        "G-clone-identity control: table {}, clone {} -> {}",
        pool.table_id(),
        clone.table_id(),
        label(&v)
    );
    assert!(matches!(v, Verdict::Allow), "the one-table answer is unchanged: {v:?}");
    assert_eq!(rep.text_table_mismatch, 0, "and nothing was refused on the way");
}
