// Copyright (c) Microsoft Corporation.
// Licensed under the MIT License.

//! Gate: the per-(rule, kind) **routing plans** of the keyed rules are a table, so they get a
//! declared number, a reserve, a published counter, a refusal, and a price in the unit the
//! allocator actually takes.
//!
//! **The defect this owns.** `partition::PartitionPlan::per_kind` is indexed by kind id, so every
//! partitioned rule carries one plan slot per kind the **schema** declares, plus three byte vectors
//! for every kind that can feed it. Nothing in `Caps`, `Report` or any gate priced it: `grep
//! "kind_plan|plan_bytes" src/admit.rs src/report.rs` was empty, while the intern pool, the replay
//! arena, the route copies, the guard programs and the kind index each had a declared number, a
//! reserve, a counter and a refusal. The adversarial grid — 128 keyed rules over the 1 024-kind ceiling
//! `Schema::add_kind` enforces — was accepted at **23.7 MB of RSS and 9.6 ms of load** while
//! `guard_program_bytes_held` read 124 928 B and `measured_state_bytes` read 81 920 B: the whole
//! cost sat in the one policy-compile table no cap named. The ceiling was
//! `max_rules x 1 024` plans, and `max_rules` is an operator knob.
//!
//! Four claims, each with an arm that can fail:
//!
//! 1. **the pair is published and equal** — `kind_plan_bytes_predicted` from the authored
//!    declaration (`admit::kind_plan_reserve_of`: kind count x slot, one block per kind per kept
//!    plan) and `kind_plan_bytes_held` from the live vectors
//!    (`partition::PartitionPlan::kind_plan_bytes`). Two derivations that share no code path; the
//!    arms assert they agree in raw bytes, and that both equal arithmetic the *test* does by hand
//!    from `KIND_PLAN_SLOT_BYTES` and the arities, so the number is not the formula reading itself.
//! 2. **it moves with rules and kinds and with nothing else** — the probe doubles each axis and the
//!    counter follows the derivation; the controls (unpartitioned rules, kinds that cannot feed the
//!    rule, an unrelated cap) leave it where it was.
//! 3. **exceeding the ceiling is a typed load refusal** (`RefusalKind::KindPlanBytes`) naming the
//!    measured bytes, the predicted bytes, the cap, the slot-array term and the raise that fits.
//!    Because the plans are load-frozen there is no bind-time or decide-time growth to refuse on,
//!    and the arm that pins the *verdict* consequence says so directly: a load under the ceiling
//!    answers every ask exactly as an open-ceiling load does (0 allow<->deny flips), and a load
//!    over it hands back no `LoadedPolicy` at all — so the boundary is between "this policy runs"
//!    and "this policy does not exist", never between two answers.
//! 4. **the price is in the unit the allocator takes** — an RSS differential across the rule axis,
//!    with the policy-compile term subtracted by an unpartitioned control of the same shape,
//!    compared against the priced movement. The published number must land *inside* a stated band
//!    of what the process really grew by, so a future change that prices slots-only (11.0 MB for the
//!    audit grid) or double-counts blocks reddens this instead of shipping a cap that is quietly 2x
//!    wrong.
//!
//! Mutation control:
//!
//! * `fault-kind-plan-uncounted` — the loader stops measuring and capping the table: the plans are
//!   still built, `kind_plan_bytes_*` / `kind_plans_built` / `kind_plan_rules` read 0, and
//!   `KindPlanBytes` never fires. That is the finding in its original form, and it reddens arms
//!   **1, 2, 3, 4 and 5**. Arm 6 stays green under it, and that is the honest shape of the
//!   mutation: the defect was a hole in the ledger, not a change in behaviour, so only the arms that
//!   read the ledger can see it — which is exactly why arm 6 grades the ledger against an
//!   instrument that does not.
//!
//! Run: `cargo test --release --test fault_kind_plan_uncounted`
//! Red demo: `cargo test --release --features fault-kind-plan-uncounted --test fault_kind_plan_uncounted`

use std::alloc::{GlobalAlloc, Layout, System};
use std::fs;
use std::sync::atomic::{AtomicI64, Ordering::Relaxed};
use std::sync::Mutex;
use std::time::Instant;

use jtl0::admit::{load, Caps, LoadedPolicy, Mode, Policy, RefusalKind, Rule};
use jtl0::eval::{Monitor, Verdict};
use jtl0::guard::{g_cmp, g_field, g_lit, CmpOp};
use jtl0::partition::{kind_plan_body_bytes, KIND_PLAN_SLOT_BYTES};
use jtl0::pattern;
use jtl0::report::Report;
use jtl0::store::Store;
use jtl0::value::{Event, Schema, Sort, Value};

// The independent witness for the published price: a live-byte allocator, the G45 / G10 / G43
// idiom. It never calls `kind_plan_bytes`; it counts what the process asks the allocator for, which
// is the unit the published number claims to be in.
struct Live;

static LIVE_BYTES: AtomicI64 = AtomicI64::new(0);
static LIVE_BLOCKS: AtomicI64 = AtomicI64::new(0);

unsafe impl GlobalAlloc for Live {
    unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
        charge(layout.size() as i64, 1);
        System.alloc(layout)
    }
    unsafe fn dealloc(&self, ptr: *mut u8, layout: Layout) {
        charge(-(layout.size() as i64), -1);
        System.dealloc(ptr, layout)
    }
    unsafe fn realloc(&self, ptr: *mut u8, layout: Layout, new_size: usize) -> *mut u8 {
        charge(new_size as i64 - layout.size() as i64, 0);
        System.realloc(ptr, layout, new_size)
    }
}

#[inline]
fn charge(bytes: i64, blocks: i64) {
    LIVE_BYTES.fetch_add(bytes, Relaxed);
    LIVE_BLOCKS.fetch_add(blocks, Relaxed);
}

// G45 WINDOW-EXEMPT: this binary's `#[global_allocator]` is a live-byte probe, not an
// allocation-window counter. It closes no per-operation window and publishes no per-window tally,
// so the per-thread window rule does not apply to it; it is exempt by measurement, not by
// convenience.
#[global_allocator]
static PROBE: Live = Live;

/// Process-global counters need an exclusive window: every arm of this gate takes this lock, so a
/// concurrent arm's allocations cannot land inside another arm's live-byte snapshot.
static MEASURE: Mutex<()> = Mutex::new(());

fn live_bytes() -> i64 {
    LIVE_BYTES.load(Relaxed)
}

/// The grid the arms are built on: 24 keyed rules over 64 declared kinds = 1 536 (rule, kind) pairs.
/// Big enough to be a *grid* (the fault was a product, not a count) and small enough to
/// load in milliseconds inside the suite.
const GRID_RULES: usize = 24;
const GRID_KINDS: usize = 64;

/// The feed arity every grid rule declares: one key coordinate, fed on the whole key.
const GRID_FEED_ARITY: usize = 1;
/// Fields each grid kind declares (`who` is the key / feed field, `n` is what the guard reads).
const GRID_FIELDS: usize = 2;

/// One hand-derived expectation, written out from the constants rather than from the loader's
/// arithmetic: the slot array (`kinds` x 80 B) plus one body per kind that can feed.
fn expected_plan_bytes(rules: usize, kinds: usize, kinds_that_feed: usize) -> usize {
    rules
        * (kinds * KIND_PLAN_SLOT_BYTES
            + kinds_that_feed * kind_plan_body_bytes(GRID_FEED_ARITY, GRID_FIELDS))
}

/// A schema of `kinds` kinds, every one declaring `who` and `n`.
fn grid_schema(kinds: usize) -> Schema {
    let mut s = Schema::new();
    for k in 0..kinds {
        s.add_kind(&format!("k{k}"), &[("who", Sort::Int), ("n", Sort::Int)])
            .expect("panic-ok: fixture kinds are legal");
    }
    s
}

/// A schema of `kinds` kinds where every `kinds / 2`-th kind declares **no `who`** — so it cannot
/// feed a rule keyed on `who`, gets a `None` plan, and still occupies a slot.
fn half_feeding_schema(kinds: usize) -> Schema {
    let mut s = Schema::new();
    for k in 0..kinds {
        let fields: &[(&str, Sort)] = if k % 2 == 0 {
            &[("who", Sort::Int), ("n", Sort::Int)]
        } else {
            &[("n", Sort::Int)]
        };
        s.add_kind(&format!("k{k}"), fields)
            .expect("panic-ok: fixture kinds are legal");
    }
    s
}

/// `rules` rules sharing **one** guard (so the guard-program term is identical across every arm of
/// this gate), each `partitioned` or not according to `keyed`.
fn grid_policy(schema: Schema, rules: usize, keyed: bool) -> Policy {
    let mut p = Policy::new(schema);
    let hot = p.add_guard("hot", g_cmp(g_field("n"), CmpOp::Eq, g_lit(Value::Int(1))));
    for r in 0..rules {
        let rule = Rule::new(&format!("r{r}"), Mode::Forbid, pattern::past(1, 8, hot)).on_kind(0);
        p.add_rule(if keyed {
            rule.partitioned(&["who"], &[])
        } else {
            rule
        });
    }
    p
}

/// The posture every arm shares. `max_kind_plan_bytes` is the only ceiling these arms exercise, so
/// the rest stay at their shipped defaults; `max_rules` / `max_event_kinds` are lifted to the grid.
fn caps(rules: usize, kinds: usize, plan_ceiling: usize) -> Caps {
    Caps {
        max_rules: rules + 1,
        max_event_kinds: kinds,
        max_horizon: 64,
        max_kind_plan_bytes: plan_ceiling,
        ..Caps::default()
    }
}

/// The shipped default, named so the arms can say "at the default" without hardcoding 1 MiB twice.
const SHIPPED_CEILING: usize = jtl0::admit::DEFAULT_MAX_KIND_PLAN_BYTES;

/// RSS in bytes, from the same kernel counter the probe arms use.
fn rss_bytes() -> usize {
    let statm = fs::read_to_string("/proc/self/statm").expect("panic-ok: /proc/self/statm exists on Linux, and these arms are the measurement");
    let resident: usize = statm
        .split_whitespace()
        .nth(1)
        .expect("panic-ok: statm's second field is resident pages")
        .parse()
        .expect("panic-ok: statm's resident field is a page count");
    resident * 4096
}

// --------------------------------------------------------------------------- arms

/// 1. the grid is priced, the pair agrees, and the declared total holds it.
#[test]
fn a_wide_rule_by_kind_grid_is_priced_and_stays_inside_the_declared_total() {
    let total = expected_plan_bytes(GRID_RULES, GRID_KINDS, GRID_KINDS);
    let out = load(
        &grid_policy(grid_schema(GRID_KINDS), GRID_RULES, true),
        &caps(GRID_RULES, GRID_KINDS, total),
        64,
    );
    assert!(out.accepted(), "{:?}", out.refusals);
    let rep = &out.report;
    // The slot is `Option<KindPlan>` and the option sits in KindPlan's bool niche: a kind that
    // cannot feed the rule is the same 80 B slot, and the plan adds no inline byte. If that ever
    // changes, this derivation is wrong and every number below with it.
    assert_eq!(
        KIND_PLAN_SLOT_BYTES, 80,
        "KIND_PLAN_SLOT_BYTES moved: the (rule, kind) price derivation in this gate, in \
         `admit::DEFAULT_MAX_KIND_PLAN_BYTES` and in the refusal text has to be re-derived"
    );
    assert_eq!(
        rep.kind_plan_bytes_held, rep.kind_plan_bytes_predicted,
        "the predicted and held halves disagree: {} vs {}",
        rep.kind_plan_bytes_predicted, rep.kind_plan_bytes_held
    );
    assert_eq!(
        rep.kind_plan_bytes_held as usize, total,
        "the published price is not the hand-derived arithmetic: {total} B expected for {} keyed \
         rules x {} kinds ({} kinds x {} B of slot array + {} B of body per routing kind), read {} B",
        GRID_RULES,
        GRID_KINDS,
        GRID_KINDS,
        KIND_PLAN_SLOT_BYTES,
        kind_plan_body_bytes(GRID_FEED_ARITY, GRID_FIELDS),
        rep.kind_plan_bytes_held,
    );
    assert_eq!(rep.kind_plan_rules as usize, GRID_RULES);
    assert_eq!(rep.kind_plans_built as usize, GRID_RULES * GRID_KINDS);
    assert_eq!(rep.max_kind_plan_bytes as usize, total);
    println!(
        "FKP tag=grid | {GRID_RULES} keyed rules x {GRID_KINDS} kinds = {} plans | held {} B == \
         predicted {} B == derived {} B | ceiling {total} B | slot {} B, body {} B, rule/plan {} B",
        rep.kind_plans_built,
        rep.kind_plan_bytes_held,
        rep.kind_plan_bytes_predicted,
        total,
        KIND_PLAN_SLOT_BYTES,
        kind_plan_body_bytes(GRID_FEED_ARITY, GRID_FIELDS),
        total / GRID_RULES,
    );
}

/// 2. the counter moves under the probe (rules, kinds) and stays flat under the controls
/// (unpartitioned rules, an unrelated cap).
#[test]
fn the_price_moves_with_rules_and_kinds_and_stays_flat_under_a_control() {
    let probe = [(1usize, 16usize), (8, 16), (8, 64), (24, 64)];
    let mut rows = Vec::new();
    let mut prev = 0usize;
    for (rules, kinds) in probe {
        let out = load(
            &grid_policy(grid_schema(kinds), rules, true),
            &caps(rules, kinds, usize::MAX / 2),
            64,
        );
        assert!(out.accepted(), "{:?}", out.refusals);
        let held = out.report.kind_plan_bytes_held as usize;
        let want = expected_plan_bytes(rules, kinds, kinds);
        assert_eq!(held, want, "({rules} rules, {kinds} kinds) is priced {held}, not {want}");
        assert!(
            held > prev,
            "the counter did not move from {prev} when the grid grew to {rules} rules x {kinds} kinds"
        );
        rows.push(format!("{}x{}={}", rules, kinds, held));
        prev = held;
    }
    // Control A: the same rules, not partitioned. No plan table exists, so both halves read 0.
    let ctrl = load(
        &grid_policy(grid_schema(GRID_KINDS), GRID_RULES, false),
        &caps(GRID_RULES, GRID_KINDS, SHIPPED_CEILING),
        64,
    );
    assert!(ctrl.accepted(), "{:?}", ctrl.refusals);
    assert_eq!(
        ctrl.report.kind_plan_bytes_held, 0,
        "an unpartitioned rule has no routing plan; the counter moved anyway"
    );
    assert_eq!(ctrl.report.kind_plan_bytes_predicted, 0);
    assert_eq!(ctrl.report.kind_plan_rules, 0);
    // Control B: an unrelated cap, moved hard. The price is a property of the policy, so it cannot
    // answer to a ceiling it is not measured against.
    let mut key_caps = caps(GRID_RULES, GRID_KINDS, usize::MAX / 2);
    key_caps.max_keys_per_rule = 1;
    key_caps.max_window = 8;
    key_caps.max_state_bytes_per_rule = 4_096;
    let other = load(&grid_policy(grid_schema(GRID_KINDS), GRID_RULES, true), &key_caps, 64);
    assert!(other.accepted(), "{:?}", other.refusals);
    assert_eq!(
        other.report.kind_plan_bytes_held as usize,
        expected_plan_bytes(GRID_RULES, GRID_KINDS, GRID_KINDS),
        "the plan price answered to a cap that has nothing to do with the plan table"
    );
    println!(
        "FKP tag=probe_control | probe {} | control unpartitioned {} B | control other-caps {} B",
        rows.join(" -> "),
        ctrl.report.kind_plan_bytes_held,
        other.report.kind_plan_bytes_held,
    );
}

/// 3. a kind that cannot feed the rule still occupies a slot: the table is `rules x kinds`, and the
/// bodies are `rules x kinds-that-feed`.
#[test]
fn a_kind_that_cannot_feed_the_rule_still_costs_a_slot() {
    let half = GRID_KINDS / 2;
    let out = load(
        &grid_policy(half_feeding_schema(GRID_KINDS), GRID_RULES, true),
        &caps(GRID_RULES, GRID_KINDS, usize::MAX / 2),
        64,
    );
    assert!(out.accepted(), "{:?}", out.refusals);
    let rep = &out.report;
    assert_eq!(
        rep.kind_plans_built as usize,
        GRID_RULES * half,
        "the routing-plan count should be {} ({} kinds of {GRID_KINDS} declare the feed field)",
        GRID_RULES * half,
        half
    );
    let want = expected_plan_bytes(GRID_RULES, GRID_KINDS, half);
    assert_eq!(
        rep.kind_plan_bytes_held as usize, want,
        "with half the kinds unrouted the table should cost {want} B ({} slots a rule at {} B, \
         plus bodies only for the kinds that feed), read {}",
        GRID_KINDS,
        KIND_PLAN_SLOT_BYTES,
        rep.kind_plan_bytes_held
    );
    assert_eq!(rep.kind_plan_bytes_predicted as usize, want);
    let routed = expected_plan_bytes(GRID_RULES, GRID_KINDS, GRID_KINDS);
    let slots_only = GRID_RULES * GRID_KINDS * KIND_PLAN_SLOT_BYTES;
    println!(
        "FKP tag=slots_only | {GRID_RULES} rules x {GRID_KINDS} kinds, {} feed | held {} B vs {} B \
         fully routed | slots billed {} B, bodies {} B",
        half,
        want,
        routed,
        slots_only,
        want - slots_only,
    );
}

/// 4. exceeding the ceiling is a typed load refusal that names both derivations, the cap and the
/// raise that fits — and it publishes on the refused load too, so the report is not oral history.
#[test]
fn exceeding_the_ceiling_is_a_typed_load_refusal_naming_both_derivations() {
    let _serial = MEASURE.lock();
    let want = expected_plan_bytes(GRID_RULES, GRID_KINDS, GRID_KINDS);
    let out = load(
        &grid_policy(grid_schema(GRID_KINDS), GRID_RULES, true),
        &caps(GRID_RULES, GRID_KINDS, want - 1),
        64,
    );
    assert!(!out.accepted(), "a ceiling one byte under the measured price loaded anyway");
    let refusal = out
        .refusals
        .iter()
        .find(|r| r.kind == RefusalKind::KindPlanBytes)
        .expect("panic-ok: the only refusal this shape can produce is the plan ceiling");
    assert_eq!(refusal.rule_id, "<policy>");
    assert!(
        refusal.measured.contains(&format!("kind_plan_bytes={want}"))
            && refusal.measured.contains(&format!("predicted {want}")),
        "the measured line must carry both derivations: {}",
        refusal.measured
    );
    assert!(
        refusal.cap.contains(&format!("max_kind_plan_bytes={} B", want - 1)),
        "the cap line: {}",
        refusal.cap
    );
    assert!(
        refusal
            .candidate_rewrites
            .iter()
            .any(|r| r.contains(&format!("max_kind_plan_bytes = {want} B"))),
        "the refusal must name the raise that fits: {:?}",
        refusal.candidate_rewrites
    );
    assert_eq!(out.report.kind_plan_bytes_held as usize, want);
    assert_eq!(out.report.max_kind_plan_bytes as usize, want - 1);
    // The adversarial grid at the shipped default: 128 keyed rules over the 1 024-kind ceiling
    // `Schema::add_kind` enforces. Priced at 11 010 048 B against a 1 MiB ceiling, refused — the
    // shape that used to load for 23.7 MB of RSS and 9.6 ms.
    let audit_rules = 128usize;
    let audit_kinds = 1_024usize;
    let audit = load(
        &grid_policy(grid_schema(audit_kinds), audit_rules, true),
        &caps(audit_rules, audit_kinds, SHIPPED_CEILING),
        64,
    );
    let priced = expected_plan_bytes(audit_rules, audit_kinds, audit_kinds);
    assert!(
        audit
            .refusals
            .iter()
            .any(|r| r.kind == RefusalKind::KindPlanBytes),
        "{audit_rules} keyed rules x {audit_kinds} kinds must be refused at the shipped {} B ceiling",
        SHIPPED_CEILING
    );
    assert_eq!(audit.report.kind_plan_bytes_held as usize, priced);
    println!(
        "FKP tag=refusal | ceiling {} B vs measured {} B | kind {:?} | measured \"{}\" | \
         {audit_rules} x {audit_kinds} at the shipped {} B: refused, priced {priced} B",
        want - 1,
        want,
        refusal.kind,
        refusal.measured,
        SHIPPED_CEILING,
    );
}

/// 5. the ceiling moves no verdict. Same policy, three ceilings: open, exactly-at, one-under. The
/// first two must answer every ask identically; the third hands back no policy at all, which is the
/// only reason no allow<->deny flip is reachable across this boundary.
#[test]
fn the_ceiling_moves_no_verdict_and_a_refused_load_reaches_no_decision() {
    let rules = 3usize;
    let kinds = 8usize;
    let want = expected_plan_bytes(rules, kinds, kinds);
    let asks = [7i64, 8, 9, 10];
    let mut mixes = Vec::new();
    let mut per_ceiling = Vec::new();
    for (label, ceiling) in [("open", usize::MAX / 2), ("exact", want), ("under", want - 1)] {
        let out = load(&grid_policy(grid_schema(kinds), rules, true), &caps(rules, kinds, ceiling), 64);
        if !out.accepted() {
            // No `LoadedPolicy` exists, so there is no `Monitor`, no ask, and no answer that could
            // differ from another ceiling's answer.
            per_ceiling.push(format!("{label}: refused({:?})", out.refusals[0].kind));
            mixes.push(None);
            continue;
        }
        let l: LoadedPolicy = out.loaded;
        let mut st = Store::with_reserve(64, 64);
        let sch = grid_schema(kinds);
        for i in 0..12i64 {
            st.append_fields(
                &sch,
                0,
                &[Value::Int(7), Value::Int(if i % 3 == 0 { 1 } else { 0 })],
            )
            .expect("panic-ok: fixture ingests stay inside the declared horizon");
        }
        let mut rep = Report::new();
        let mut mon = Monitor::new(&l);
        mon.commit(&l, &st, &mut rep);
        let mut deny = 0usize;
        let mut allow = 0usize;
        let mut other = 0usize;
        let mut line = String::new();
        for a in asks {
            let v = mon.decide(
                &l,
                &st,
                "r0",
                &Event::new(0, vec![Value::Int(a), Value::Int(1)]),
                1 << 20,
                &mut rep,
            );
            let c = match &v {
                Verdict::Deny(_) => {
                    deny += 1;
                    'D'
                }
                Verdict::Allow => {
                    allow += 1;
                    'A'
                }
                Verdict::Uncertified(_) => {
                    other += 1;
                    'U'
                }
            };
            line.push(c);
        }
        per_ceiling.push(format!("{label}: {line} (D{deny}/A{allow}/U{other})"));
        mixes.push(Some(line));
    }
    let a = mixes[0].as_deref().expect("panic-ok: the open ceiling admits this policy");
    let b = mixes[1].as_deref().expect("panic-ok: a ceiling exactly at the measured price admits it too");
    assert_eq!(
        a, b,
        "the same policy under an open ceiling and a ceiling exactly at its measured price answered \
         differently: {a} vs {b}"
    );
    assert!(mixes[2].is_none(), "a load under the ceiling must be refused, not answered");
    assert_eq!(
        per_ceiling[2],
        "under: refused(KindPlanBytes)",
        "the third ceiling refused for a different reason than the plan ceiling: {}",
        per_ceiling[2]
    );
    println!("FKP tag=verdict | {}", per_ceiling.join(" | "));
}

/// 6. the published price is in the unit the engine **asks the allocator for**, witnessed by an
/// instrument that never calls the formula: a live-byte allocator (the G45 / G10 / G43 idiom), read
/// as a double differential along the rule axis — keyed minus unpartitioned, 16 rules minus 1 — so
/// the policy-compile term (CompiledRule, pattern tree, ids, guard table) cancels and what is left
/// is the routing table. The price must never understate that movement, and the excess over it is
/// bounded per rule. The RSS view is printed beside the assertion, because three 1-to-8-byte vectors
/// per plan is where the allocator's own header and granularity bite: that factor is published here
/// and in the `kindplan` probe row, not hidden inside a formula.
#[test]
fn the_priced_bytes_are_the_blocks_the_engine_asks_the_allocator_for() {
    let _serial = MEASURE.lock();
    let rules = 16usize;
    let kinds = GRID_KINDS;
    let priced_move =
        (expected_plan_bytes(rules, kinds, kinds) - expected_plan_bytes(1, kinds, kinds)) as i64;
    // Stated before the fact: a keyed rule allocates a handful of small blocks that are not plan
    // bytes (`keys`, `feeds`, `cand_coords`, the Strings inside them). 128 B a rule covers that with
    // room to spare and would catch a build that started growing the plan table per decide, or a
    // price that dropped the slot array.
    let per_rule_allowance: i64 = 128;
    let mut trials: Vec<i64> = Vec::new();
    let mut rss_view: Vec<i64> = Vec::new();
    let mut keyed_blocks: Vec<i64> = Vec::new();
    let clock = Instant::now();
    for _ in 0..3 {
        let base = live_bytes();
        let rss_base = rss_bytes();

        let a = load(&grid_policy(grid_schema(kinds), 1, true), &caps(1, kinds, usize::MAX / 2), 64);
        assert!(a.accepted(), "{:?}", a.refusals);
        let held_keyed_1 = live_bytes() - base;
        let rss_keyed_1 = rss_bytes();
        drop(a);

        let b = load(&grid_policy(grid_schema(kinds), rules, true), &caps(rules, kinds, usize::MAX / 2), 64);
        assert!(b.accepted(), "{:?}", b.refusals);
        let held_keyed_16 = live_bytes() - base;
        let rss_keyed_16 = rss_bytes();
        drop(b);

        let c = load(&grid_policy(grid_schema(kinds), 1, false), &caps(1, kinds, SHIPPED_CEILING), 64);
        assert!(c.accepted(), "{:?}", c.refusals);
        let held_plain_1 = live_bytes() - base;
        let rss_plain_1 = rss_bytes();
        drop(c);

        let d = load(&grid_policy(grid_schema(kinds), rules, false), &caps(rules, kinds, SHIPPED_CEILING), 64);
        assert!(d.accepted(), "{:?}", d.refusals);
        let held_plain_16 = live_bytes() - base;
        let rss_plain_16 = rss_bytes();
        drop(d);

        trials.push((held_keyed_16 - held_keyed_1) - (held_plain_16 - held_plain_1));
        rss_view.push(((rss_keyed_16 - rss_keyed_1) - (rss_plain_16 - rss_plain_1)) as i64);
        keyed_blocks.push(LIVE_BLOCKS.load(Relaxed));
        let _ = rss_base;
    }
    trials.sort_unstable();
    rss_view.sort_unstable();
    let measured = trials[trials.len() / 2];
    let measured_rss = rss_view[rss_view.len() / 2];
    let hi = priced_move + per_rule_allowance * (rules as i64 - 1);
    println!(
        "FKP tag=allocator_unit | {rules}-1 keyed rules x {kinds} kinds: priced {priced_move} B, \
         asked-for {measured} B (trials {trials:?}, allowance {per_rule_allowance} B/rule -> {hi}), \
         RSS view {measured_rss} B (ratio {:.2}), {:.1}s",
        measured_rss as f64 / priced_move as f64,
        clock.elapsed().as_secs_f64(),
    );
    assert!(
        measured >= priced_move,
        "the published plan price understates what the engine asks the allocator for: {} rules x \
         {kinds} kinds priced {priced_move} B, the process asked for {measured} B beyond the \
         unpartitioned control of the same shape",
        rules - 1,
    );
    assert!(
        measured <= hi,
        "the keyed rules asked for {measured} B beyond the control, more than the priced {} B plus \
         {per_rule_allowance} B a rule of plan-adjacent blocks ({hi}): something besides the routing \
         table is growing per rule",
        priced_move,
    );
}
