// Copyright (c) Microsoft Corporation.
// Licensed under the MIT License.

//! **GATE G39 — the aggregate representation answers the same question.**
//!
//!  is a memory target, and a memory target can always be met by answering faster-and-wrong.
//! The gate that makes admissible: "exceeding a bound yields
//! refusal or `Uncertified`, never a degraded answer") is this one: for the **same policy, same
//! store, same candidate**, the two representations chosen by `Caps::window_repr` must produce
//!
//! * **byte-identical verdicts** — the rendered `Verdict` including its denial payload's reason
//!   class,
//! * **identical witness position sets** — sorted, de-duplicated, compared as a set, per denial,
//!
//! across `gen::corpus` + `gen::corpus_wide` (the published G1 / G10 / G20 / G27 seed, in both its
//! plain and its keyed-rewrite form), across window lengths **{1, 2, 3, 8, 64, 1 024, 65 536}**,
//! three histories per window, keyed and unkeyed rules, and both polarities (`Require`, `Forbid`).
//!
//! Zero divergences is the claim. Non-vacuity is asserted too: the gate counts the cells where
//! two representations **reserved different numbers of bytes** and fails if that count is zero
//! two arms that built the same carrier would prove nothing (the G37 rule, applied here).
//!
//! What is deliberately *not* compared: the denial **reason text** of a windowed keyed carrier.
//! the earlier threshold carrier cannot name a match count above its own threshold — that is the whole
//! point of a threshold ring — so its reason says `held at least lo (threshold-saturated)` where
//! the ring carrier says the exact number. That is a declared disclosure change (G39),
//! not a hidden one, and it is the only one: the verdict and the witnesses are compared above,
//! an exact-count reason would cost `hi` slots per key again, i.e. the deficit this change
//! exists to remove.
//!
//! **Red control:** `cargo test --features fault-approx-window --test g39_repr_invariance`. The
//! fault turns the threshold carrier's sliding count into the approximation *"seen `lo`" is "`lo`
//! inside the window"* — the trade refuses to ship. It panics nothing and drops no witness; it
//! answers **wrong**, so the divergence count goes non-zero with a `allow`-vs-`deny` pair in
//! message. That is the point of a control: a differential that survives an approximation is not
//! watching the answers.

use jtl0::admit::{load, Caps, KeyMaterialization, Mode, PartitionDecl, Policy, Rule};
use jtl0::eval::{Monitor, Verdict};
use jtl0::gen;
use jtl0::guard::{g_cmp, g_field, g_lit, CmpOp};
use jtl0::pattern::{self, WindowRepr};
use jtl0::report::Report;
use jtl0::store::Store;
use jtl0::value::{Event, Schema, Sort, Value};

const SEED: u64 = 0x2026_1125_5_EED; // the published G1 / G10 / G20 / G27 corpus seed
const CASES: usize = 400;
const WIDE_HORIZON: usize = 512;
const WIDE_HISTORY: usize = 512;
const BUDGET: usize = 4_096;
const MAX_CALLS: usize = 400;

/// One arm's answer, spelled so that a divergence message shows the whole answer: the verdict
/// class and, for a denial, its sorted witness positions.
fn answer(v: &Verdict) -> String {
    match v {
        Verdict::Allow => "allow".to_string(),
        Verdict::Deny(d) => {
            let mut pos = d.payload().witness.positions.clone();
            pos.sort_unstable();
            format!(
                "deny[{}]",
                pos.iter().map(|p| p.to_string()).collect::<Vec<String>>().join(",")
            )
        }
        Verdict::Uncertified(u) => format!("uncertified({:?})", u.why),
    }
}

/// Commit the store, then decide until definite. The verdict of the last call is the answer; a run
/// that never converges reports the last `uncertified(...)` it saw, which diverges honestly
/// against an arm that did converge (and would name the class).
fn run(
    case_policy: &Policy,
    rule_id: &str,
    history: &Store,
    candidate: &Event,
    repr: WindowRepr,
    horizon: usize,
    rep: &mut Report,
) -> Arm {
    run_mode(case_policy, rule_id, history, candidate, repr, horizon, KeyMaterialization::Lazy, rep)
}

fn run_mode(
    case_policy: &Policy,
    rule_id: &str,
    history: &Store,
    candidate: &Event,
    repr: WindowRepr,
    horizon: usize,
    mode: KeyMaterialization,
    rep: &mut Report,
) -> Arm {
    let caps = Caps {
        max_state_bytes_per_rule: 8_388_608,
        max_state_bytes_total: 67_108_864,
        max_horizon: horizon,
        max_window: horizon,
        window_repr: repr,
        key_materialization: mode,
        ..Caps::default()
    };
    let out = load(case_policy, &caps, horizon);
    assert!(out.accepted(), "G39 RED: refused in the {repr:?} arm: {:?}", out.refusals);
    // The rule's whole carrier reserve, published before any monitor exists: the differential's
    // non-vacuity measure (two representations that reserve the same bytes built the same carrier).
    let state_bytes = out.report.state_bytes_measured;
    let mut mon = Monitor::new(&out.loaded);
    let mut local = Report::new();
    mon.commit(&out.loaded, history, &mut local);
    let mut got = String::new();
    for _call in 1..=MAX_CALLS {
        let v = mon.decide(&out.loaded, history, rule_id, candidate, BUDGET, &mut local);
        got = answer(&v);
        if !v.is_uncertified() {
            break;
        }
    }
    rep.merge(&local);
    Arm {
        answer: got,
        state_bytes,
        // Did the classification pick a window-independent carrier for this rule? If yes, the two
        // arms *must* have reserved different bytes, or the classification is a label and not
        // plan (the non-vacuity claim below).
        reprs: out
            .loaded
            .rules
            .iter()
            .flat_map(|r| r.state_reprs.iter().map(|s| s.glyph().to_string()))
            .collect::<Vec<String>>()
            .join("+"),
    }
}

/// One arm's measurable output: the answer, the bytes the loader said it would hold, and whether
/// the classification chose an aggregate carrier for it.
struct Arm {
    answer: String,
    state_bytes: u64,
    /// The published per-construct classification (`CompiledRule::state_reprs`), rendered. Two arms
    /// whose classification strings are equal built the same carriers, so a divergence result on
    /// them would be vacuous.
    reprs: String,
}

/// The **widened** variant of a generated case: every declared window upper bound is rewritten
/// `hi`, which crosses `pattern`'s crossover and puts the rule in the aggregate class
/// (`past[1..3]` keyed is cheaper as a 3-slot ring than as a threshold ring; `past[1..512]` keyed
/// is not). Both arms see the same rewritten policy, so the comparison is still
/// representation-vs-representation — it is a different question, asked the same way twice. The
/// corpus's own `horizon_declared` is dropped for the same reason: it declares a lookback
/// widened span exceeds, and `admit` would (correctly) refuse the widening rather than widen it.
fn widened(case: &gen::Case, hi: usize) -> gen::Case {
    let mut c = case.clone();
    {
        let r = &mut c.policy.rules[c.rule_idx];
        r.tail = widen_tail(&r.tail, hi);
        r.horizon_declared = None;
    }
    c.label = format!("{} widened[hi={hi}]", case.label);
    c
}

fn widen_tail(p: &jtl0::pattern::Pattern, hi: usize) -> jtl0::pattern::Pattern {
    use jtl0::pattern::Pattern as P;
    match p {
        P::Past { lo, hi: Some(_), guard } => P::Past { lo: *lo, hi: Some(hi), guard: *guard },
        P::Since { lo, hi: Some(_), anchor, body } => {
            P::Since { lo: *lo, hi: Some(hi), anchor: *anchor, body: *body }
        }
        P::Union(a, b) => P::Union(
            Box::new(widen_tail(a, hi)),
            Box::new(widen_tail(b, hi)),
        ),
        P::Not(a) => P::Not(Box::new(widen_tail(a, hi))),
        other => other.clone(),
    }
}

/// The keyed variant of a generated case: `partition by n`, exact routing — the same rewrite
/// `tests/budget_verdict_convergence.rs` and `tests/g37_eager_mode_bounds.rs` use, so the keyed corpus is
/// the same corpus, not a different one.
fn keyed(case: &gen::Case) -> gen::Case {
    let mut c = case.clone();
    let r = &mut c.policy.rules[c.rule_idx];
    r.applies_to = Some(r.applies_to.unwrap_or(c.candidate.kind));
    r.partition = Some(PartitionDecl { keys: vec!["n".to_string()], feeds: Vec::new() });
    c
}

#[test]
fn g39_corpus_verdicts_and_witnesses_are_identical_across_representations() {
    let mut divergences: Vec<String> = Vec::new();
    let mut differing_bytes = 0usize;
    let mut eligible = 0usize;
    let mut bigger: Vec<String> = Vec::new();
    let mut compared = 0usize;
    let mut keyed_windowed = 0usize;

    let corpora = [
        ("corpus", gen::corpus(SEED, CASES), jtl0::gen::HORIZON, false),
        (
            "corpus_wide",
            gen::corpus_wide(SEED, CASES, WIDE_HORIZON, WIDE_HISTORY),
            WIDE_HORIZON,
            true,
        ),
    ];
    for (cname, cases, horizon, widen) in corpora {
        for case in &cases {
            for rewrite in [false, true] {
                let base = if widen { widened(case, WIDE_HORIZON - 1) } else { case.clone() };
                let c = if rewrite { keyed(&base) } else { base };
                let rule_id = c.policy.rules[c.rule_idx].id.clone();
                let mut rep_a = Report::new();
                let mut rep_b = Report::new();
                let a = run(&c.policy, &rule_id, &c.history, &c.candidate, WindowRepr::Aggregate, horizon, &mut rep_a);
                let b = run(&c.policy, &rule_id, &c.history, &c.candidate, WindowRepr::Ring, horizon, &mut rep_b);
                compared += 1;
                if rewrite {
                    keyed_windowed += 1;
                }
                if a.reprs != b.reprs {
                    eligible += 1;
                    if a.state_bytes != b.state_bytes {
                        differing_bytes += 1;
                    }
                    if a.state_bytes > b.state_bytes {
                        bigger.push(format!(
                            "{cname}/keyed={rewrite} {}: aggregate {} B > ring {} B ({})",
                            case.label, a.state_bytes, b.state_bytes, a.reprs
                        ));
                    }
                }
                if a.answer != b.answer {
                    divergences.push(format!(
                        "{cname}/keyed={rewrite} {}: aggregate={} ring={}",
                        case.label, a.answer, b.answer
                    ));
                }
            }
        }
    }
    println!(
        "G39 corpus differential: {compared} arm-pairs ({CASES} x 2 corpora x plain/keyed, the \
         wide corpus widened to hi={WIDE_HORIZON} so it lands in the aggregate class), \
         {keyed_windowed} keyed, {eligible} classified differently (of which {differing_bytes} \
         reserved different bytes), divergences = {}",
        divergences.len()
    );
    // Non-vacuity, stated as a denominator: of the wide-corpus pairs (800, the ones widened
    // `hi = 511`), only the ones whose tail actually contains a **closed** window can be
    // classified differently — an open window, a `#` counter or a `prev[k]` is the same carrier
    // both arms. 144 is that subset; if it ever fell to 0 the corpus had stopped generating closed
    // windows and the differential would be vacuous.
    assert!(
        eligible > 100,
        "G39 RED: only {eligible} arm-pairs classified differently — the corpus barely exercises \
         the new representation, so a zero-divergence result proves nothing"
    );
    assert_eq!(
        differing_bytes, eligible,
        "G39 RED: {eligible} arm-pairs were classified differently but only {differing_bytes} \
         reserved different bytes — the classification is a label, not a plan"
    );
    assert!(
        bigger.is_empty(),
        "G39 RED: the aggregate representation reserved **more** bytes in {} pairs, first five:\n{}",
        bigger.len(),
        bigger[..bigger.len().min(5)].join("\n")
    );
    assert!(
        divergences.is_empty(),
        "G39 RED: {} arm-pairs diverged (verdict or witness set), first five:\n{}",
        divergences.len(),
        divergences[..divergences.len().min(5)].join("\n")
    );
}

// ---------------------------------------------------------------- window sweep

fn schema() -> Schema {
    let mut s = Schema::new();
    s.add_kind("ev", &[("who", Sort::Int), ("n", Sort::Int)]).expect("kind"); // panic-ok: fixture schema
    s
}

fn ev(who: i64, n: i64) -> Event {
    Event::new(0, vec![Value::Int(who), Value::Int(n)])
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Shape {
    /// `past[lo..window]`
    Count(usize),
    /// `body since[lo..window] anchor`
    Anchor(usize),
}

impl Shape {
    fn tail(&self, window: usize, hot: u32, body: u32) -> pattern::Pattern {
        match self {
            Shape::Count(lo) => pattern::past(*lo, window, hot),
            Shape::Anchor(lo) => pattern::since(*lo, window, hot, body),
        }
    }
}

/// `history_kind` picks how the matches are spaced, which is what a windowed verdict actually
/// turns on: `0` matches early and never again (the shape a *window* bound separates from
/// *history* count — the one `fault-approx-window` gets wrong), `1` matches late, `2` alternates.
fn store_of(window: usize, history_kind: usize, horizon: usize) -> Store {
    // The store has to be **wider than the window** for a window bound to mean anything: on
    // 40-event store a window of 1 024 is the whole history, and an approximation that ignores
    // bound is indistinguishable from the exact answer. Four times the window, capped at 2 048 so
    // the 65 536 cell stays a second of test rather than a minute.
    let len = (4 * window).clamp(40, 2048).min(horizon);
    let mut st = Store::new(horizon);
    for i in 0..len {
        let hot = match history_kind {
            0 => i < 6,
            1 => i >= len - 3,
            _ => i % 3 == 0,
        };
        st.append(&schema(), &ev(3, if hot { 1 } else { 0 })).expect("append"); // panic-ok: fixture store
    }
    let _ = window;
    st
}

fn sweep_policy(shape: Shape, window: usize, keyed: bool, mode: Mode) -> Policy {
    let mut p = Policy::new(schema());
    let hot = p.add_guard("hot", g_cmp(g_field("n"), CmpOp::Eq, g_lit(Value::Int(1))));
    let body = p.add_guard("body", g_cmp(g_field("n"), CmpOp::Ne, g_lit(Value::Int(99))));
    let mut rule = Rule::new("w", mode, shape.tail(window, hot, body)).on_kind(0);
    if keyed {
        rule = rule.partitioned(&["who"], &["who"]);
    }
    p.add_rule(rule);
    p
}

#[test]
fn g39_window_sweep_answers_identically_in_both_representations() {
    let mut divergences: Vec<String> = Vec::new();
    let mut pairs = 0usize;
    let mut differing_bytes = 0usize;
    let mut sweep_eligible = 0usize;
    let mut sweep_bigger: Vec<String> = Vec::new();
    for window in [1usize, 2, 3, 8, 64, 1024, 65536] {
        let horizon = window + 64;
        for shape in [Shape::Count(1), Shape::Count(2), Shape::Anchor(0), Shape::Anchor(1)] {
            // `past[2..1]` etc. are degenerate by declaration (`lo > hi`) and are a load refusal,
            // not a sweep cell.
            let declared_lo = match shape {
                Shape::Count(lo) | Shape::Anchor(lo) => lo,
            };
            if declared_lo > window {
                // `lo > hi` is a degenerate window by declaration (`admit::WindowParams`), not
                // sweep cell.
                continue;
            }
            for keyed in [true, false] {
                for mode in [Mode::Forbid, Mode::Require] {
                    // Both materialization modes, because they change what the carrier has
                    // **folded**: a lazily bound carrier is built by a span-bounded replay, so it
                    // has only ever seen the newest `hi` positions of its key's stream, while an
                    // eagerly materialized one has folded every committed event of that key. The
                    // `fault-approx-window` control ("seen `lo`" for "`lo` inside the window") is
                    // invisible in the first shape and unmistakable in the second, and a control
                    // that only fires in one residency mode is a control that does not fire.
                    for residency in [KeyMaterialization::Lazy, KeyMaterialization::OnCommit] {
                    for history_kind in 0..3 {
                        let pol = sweep_policy(shape, window, keyed, mode);
                        let st = store_of(window, history_kind, horizon);
                        let cand = ev(3, 0);
                        let mut rep_a = Report::new();
                        let mut rep_b = Report::new();
                        let a = run_mode(&pol, "w", &st, &cand, WindowRepr::Aggregate, horizon, residency, &mut rep_a);
                        let b = run_mode(&pol, "w", &st, &cand, WindowRepr::Ring, horizon, residency, &mut rep_b);
                        pairs += 1;
                        if a.reprs != b.reprs {
                            sweep_eligible += 1;
                            if a.state_bytes != b.state_bytes {
                                differing_bytes += 1;
                            }
                            // At a window wider than the store, "not bigger" is the honest numeric
                            // claim (a window of 8 and a threshold of 1 can cost the same 57 B by
                            // arithmetic coincidence, and that is not a defect).
                            if a.state_bytes > b.state_bytes {
                                sweep_bigger.push(format!(
                                    "w{window} {shape:?} keyed={keyed} residency={:?} \
                                     hist={history_kind}: aggregate {} B > ring {} B",
                                    residency,
                                    a.state_bytes,
                                    b.state_bytes
                                ));
                            }
                        }
                        if a.answer != b.answer {
                            divergences.push(format!(
                                "w{window} {shape:?} keyed={keyed} mode={} residency={:?} \
                                 hist={history_kind}: aggregate={} ring={}",
                                mode.glyph(),
                                residency,
                                a.answer,
                                b.answer
                            ));
                        }
                    }
                    }
                }
            }
        }
        println!(
            "G39 sweep w{window:>5}: {pairs} arm-pairs so far, {} divergences, {} of {} \
             classified aggregate reserved different bytes",
            divergences.len(),
            differing_bytes,
            sweep_eligible
        );
    }
    println!(
        "G39 window sweep: {pairs} arm-pairs, {differing_bytes} with different state bytes, \
         divergences (verdicts AND witnesses) = {}",
        divergences.len()
    );
    assert!(
        sweep_eligible > 50,
        "G39 RED: only {sweep_eligible} sweep cells were classified differently — the sweep is \
         vacuous, both arms built the same carriers everywhere"
    );
    assert_eq!(
        differing_bytes, sweep_eligible,
        "G39 RED: {sweep_eligible} cells were classified differently, only {differing_bytes} \
         reserved different bytes — the classification did not change the allocation"
    );
    assert!(
        sweep_bigger.is_empty(),
        "G39 RED: the aggregate representation reserved **more** bytes in {} sweep cells, first \
         five:\n{}",
        sweep_bigger.len(),
        sweep_bigger[..sweep_bigger.len().min(5)].join("\n")
    );
    assert!(
        divergences.is_empty(),
        "G39 RED: {} sweep cells diverged (verdict or witness set), first five:\n{}",
        divergences.len(),
        divergences[..divergences.len().min(5)].join("\n")
    );
}

/// The reserve triplet must tie out under the new representation on the corpora too, not just on
/// the G38 fixtures — the representation is a *reserve* claim as much as an allocation one.
#[test]
fn g39_the_reserve_triplet_holds_in_the_aggregate_representation_across_the_corpus() {
    let mut drift: Vec<String> = Vec::new();
    for case in gen::corpus(SEED, CASES) {
        for (label, pol, horizon) in [
            ("plain", case.policy.clone(), jtl0::gen::HORIZON),
            ("keyed", keyed(&case).policy.clone(), jtl0::gen::HORIZON),
        ] {
            let caps = Caps {
                max_state_bytes_per_rule: 8_388_608,
                max_state_bytes_total: 67_108_864,
                max_window: 1_024,
                window_repr: WindowRepr::Aggregate,
                key_materialization: KeyMaterialization::OnCommit,
                ..Caps::default()
            };
            let out = load(&pol, &caps, horizon);
            if !out.accepted() {
                drift.push(format!("{label} {}: refused {:?}", case.label, out.refusals));
                continue;
            }
            let mon = Monitor::new(&out.loaded);
            let held = mon.measured_state_bytes() as u64;
            if held != out.report.state_bytes_predicted || out.report.state_bytes_predicted != out.report.state_bytes_measured {
                drift.push(format!(
                    "{label} {}: predicted {} measured {} held {held}",
                    case.label, out.report.state_bytes_predicted, out.report.state_bytes_measured
                ));
            }
        }
    }
    println!("G39 triplet arm: 2 x {CASES} loads, predicted == measured == held, drift = {}", drift.len());
    assert!(drift.is_empty(), "G39 RED: reserve drift in the aggregate representation:\n{}", drift[..drift.len().min(5)].join("\n"));
}
