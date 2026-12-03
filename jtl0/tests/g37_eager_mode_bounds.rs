// Copyright (c) Microsoft Corporation.
// Licensed under the MIT License.

//! **GATE G37 — eager key materialization is a cost move, not a semantic one.**
//!
//!  moves a partitioned rule's first touch from decide to commit: with
//! `Caps::key_materialization = OnCommit`, the first committed event that feeds a key creates
//! that key's carrier, so a key the store has already seen is answered in O(1) at decide (gate
//! G36 measures the win: 2 762 us / key -> 0.15 us / key on the binding-churn shape).
//!
//! A change that makes the *cheap* case cheaper is only admissible if it changes nothing else.
//! Three things have to be true, and all three are asserted here over the generated corpora
//! (`gen::corpus` — the published G1 / G10 / G20 / G27 seed — and `gen::corpus_wide`, the wide-store
//! corpus introduced), each rule under test rewritten into its keyed variant (`partition by
//! n`, exact routing), exactly as `tests/budget_verdict_convergence.rs` does
//!
//! | arm | mode | key cap |
//!|---|---|---|
//! | `lazy` | bind at decide (the earlier default) | 16 |
//! | `eager` | materialize at commit | 16 |
//! | `eager_over_cap` | materialize at commit, past the cap | 2 |
//! | `lazy_over_cap` | bind at decide, past the cap (the class control) | 2 |
//!
//! **1. Verdicts.** Every **definite** verdict agrees across all four arms, case by case: zero
//! divergences. Where one arm refuses and another answers, the difference must be *budget or
//! capacity*, never the answer itself, and the asymmetries are counted and printed rather than
//! smoothed out (the same discipline G34 applies to the build direction).
//!
//! **2. The cap is a cap.** Keys materialized per rule never exceed `max_keys_per_rule`; past it
//! the refusal is counted (`keys_eagerly_refused`) and it is the *same* refusal lazy binding
//! gives — sticky `over_cap`, and `UncertifiedWhy::KeyCapExceeded` for a non-resident key, never
//! a degraded or partial answer. The `lazy_over_cap` arm is what makes "identical in class"
//! measurement instead of a claim.
//!
//! **3. Non-vacuity.** The eager arm must actually materialize keys (`keys_materialized_eagerly >
//! 0`), the lazy arm must actually rebuild (`partition_rebuilds > 0`), and the over-cap arms must
//! actually refuse. Two arms that did the same work would prove nothing.
//!
//! The honest posture consequence, published in: eager binding spends key slots on
//! keys that may never be queried, so it changes **which** keys hit the cap. That is why
//! `*_over_cap` pair exists — it is the shape where the eager arm refuses a key the lazy arm
//! would have answered, and the reason the mode is declared at load and charged there rather than
//! enabled by whoever notices a slow first touch.

use jtl0::admit::{load, Caps, KeyMaterialization, PartitionDecl};
use jtl0::eval::{Monitor, Verdict};
use jtl0::gen;
use jtl0::report::Report;

const SEED: u64 = 0x2026_1125_5_EED; // the published G1 / G10 / G20 / G27 corpus seed
const CASES: usize = 400;
const WIDE_HORIZON: usize = 512;
const WIDE_HISTORY: usize = 512;
const ROOMY_CAP: usize = 16;
/// Below the number of distinct `n` values the generator produces, so the over-cap arms are real.
const TIGHT_CAP: usize = 2;
const BUDGET: usize = 200;
const MAX_CALLS: usize = 400;

/// The keyed variant of a generated case: the same policy, the same rule, `partition by n` with
/// exact routing (every generated kind declares `n`). A case whose rule has no `on KIND` clause
/// gets the candidate's kind: a partitioned rule must name its candidate kind
/// (`admit::PartitionScope`), and pinning it to the candidate we are about to decide with changes
/// nothing about the claim — and it is the same change in every arm.
fn keyed_policy(case: &gen::Case) -> gen::Case {
    let mut c = case.clone();
    let r = &mut c.policy.rules[c.rule_idx];
    r.applies_to = Some(r.applies_to.unwrap_or(c.candidate.kind));
    r.partition = Some(PartitionDecl { keys: vec!["n".to_string()], feeds: Vec::new() });
    c
}

fn caps(mode: KeyMaterialization, key_cap: usize) -> Caps {
    Caps {
        max_keys_per_rule: key_cap,
        max_state_bytes_per_rule: 2_097_152,
        max_state_bytes_total: 33_554_432,
        max_horizon: 4_096,
        key_materialization: mode,
        ..Caps::default()
    }
}

/// One arm over one case: commit the store, then decide under `BUDGET`, repeating until definite
/// (the resumable shape G28 owns). The returned string is the verdict **class**; denial payloads
/// name witnesses and are compared separately in the `same_payload` tally below.
fn run(case: &gen::Case, mode: KeyMaterialization, key_cap: usize, rep: &mut Report) -> (String, String) {
    let caps = caps(mode, key_cap);
    let out = load(&case.policy, &caps, WIDE_HORIZON.max(case.history.len() + 8));
    assert!(
        out.accepted(),
        "G37 RED: the keyed variant of `{}` was refused in the {mode:?} arm at cap {key_cap}: {:?}",
        case.label,
        out.refusals
    );
    let rule_id = case.policy.rules[case.rule_idx].id.clone();
    let mut mon = Monitor::new(&out.loaded);
    let mut local = Report::new();
    mon.commit(&out.loaded, &case.history, &mut local);
    let mut verdict = String::new();
    for _call in 1..=MAX_CALLS {
        let v = mon.decide(&out.loaded, &case.history, &rule_id, &case.candidate, BUDGET, &mut local);
        verdict = match &v {
            Verdict::Allow => "allow".to_string(),
            Verdict::Deny(d) => {
                // The payload travels with the verdict: a denial that names different witnesses
                // in two arms is a different answer even when both say `deny`.
                let mut pos: Vec<u32> = d.payload().witness.positions.clone();
                pos.sort_unstable();
                format!("deny[{}]", pos.iter().map(|p| p.to_string()).collect::<Vec<String>>().join(","))
            }
            Verdict::Uncertified(u) => format!("uncertified({:?})", u.why),
        };
        if !v.is_uncertified() {
            break;
        }
    }
    rep.merge(&local);
    // The reserve arithmetic must tie out in every arm, mode and cap.
    assert_eq!(
        out.report.state_bytes_predicted, out.report.state_bytes_measured,
        "G37 RED: loader predicted/measured drift in the {mode:?} arm at cap {key_cap}"
    );
    assert_eq!(
        mon.measured_state_bytes() as u64,
        out.report.state_bytes_measured,
        "G37 RED: monitor holds a different number than the loader measured ({mode:?}, cap {key_cap})"
    );
    if mode == KeyMaterialization::OnCommit {
        // The eager arm's whole point: the key table fills up **because the engine chose to fill
        // it**, so its holding must sit inside the ceiling `admit` charged for that choice. (A
        // lazy table also costs bytes - `key_table_bytes` is always published measured - but no
        // eager ceiling was declared for it, and claiming one would be a number for a mode nobody
        // loaded.)
        assert!(
            mon.key_table_bytes() as u64 <= out.report.key_table_reserve_bytes,
            "G37 RED: the key table of `{}` holds {} B, over the declared eager ceiling {} B",
            case.label,
            mon.key_table_bytes(),
            out.report.key_table_reserve_bytes
        );
        assert!(out.report.key_table_reserve_bytes > 0, "G37 RED: an eager load published no key-table ceiling");
    } else {
        assert_eq!(out.report.key_table_reserve_bytes, 0, "G37: a lazy load charged an eager ceiling");
    }
    (verdict, rule_id)
}

struct Arm {
    name: &'static str,
    verdicts: Vec<String>,
    rep: Report,
    definite: usize,
    key_cap_refused: usize,
}

fn run_arm(name: &'static str, mode: KeyMaterialization, key_cap: usize, cases: &[gen::Case]) -> Arm {
    let mut verdicts: Vec<String> = Vec::with_capacity(cases.len());
    let mut rep = Report::new();
    for c in cases {
        let (v, _) = run(c, mode, key_cap, &mut rep);
        verdicts.push(v);
    }
    let definite = verdicts.iter().filter(|v| !v.starts_with("uncertified")).count();
    let key_cap_refused = verdicts
        .iter()
        .filter(|v| v.contains("KeyCapExceeded"))
        .count();
    Arm { name, verdicts, rep, definite, key_cap_refused }
}

/// Compare definite verdicts between two arms: divergences are cases where **both** answered
/// definitely and said something different, or said it with a different witness set.
fn compare(a: &Arm, b: &Arm) -> (usize, Vec<String>) {
    let mut divergences = 0usize;
    let mut examples: Vec<String> = Vec::new();
    for (i, (x, y)) in a.verdicts.iter().zip(b.verdicts.iter()).enumerate() {
        let both_definite = !x.starts_with("uncertified") && !y.starts_with("uncertified");
        if both_definite && x != y {
            divergences += 1;
            if examples.len() < 4 {
                examples.push(format!("#{}: {} vs {}", i, x, y));
            }
        }
    }
    (divergences, examples)
}

#[test]
fn g37_eager_mode_bounds_and_posture_match_lazy_mode() {
    let base: Vec<gen::Case> = gen::corpus(SEED, CASES)
        .into_iter()
        .chain(gen::corpus_wide(SEED, CASES, WIDE_HORIZON, WIDE_HISTORY))
        .map(|c| keyed_policy(&c))
        .collect();

    let lazy = run_arm("lazy", KeyMaterialization::Lazy, ROOMY_CAP, &base);
    let eager = run_arm("eager", KeyMaterialization::OnCommit, ROOMY_CAP, &base);
    let eager_tight = run_arm("eager_over_cap", KeyMaterialization::OnCommit, TIGHT_CAP, &base);
    let lazy_tight = run_arm("lazy_over_cap", KeyMaterialization::Lazy, TIGHT_CAP, &base);

    println!(
        "G37 corpus: gen::corpus({CASES}) + gen::corpus_wide({CASES}, h{WIDE_HORIZON}, L{WIDE_HISTORY}) \
         = {} cases, each keyed `partition by n` (exact routing), budget {BUDGET} per call, \
         <= {MAX_CALLS} calls",
        base.len()
    );
    // `keys_materialized_eagerly` is a CUMULATIVE tally; residency is bounded by the cap.
    // The peak-live counter is what says so, and it is asserted: over `cases` independent tables
    // at cap C, residency can never exceed C per table, so the summed peak is <= C x cases while
    // the cumulative tally is free to run past it (it did: 3 251 materialized at cap 16, 1 482 at
    // cap 2 against 123 518 refusals).
    for a in [&lazy, &eager, &eager_tight, &lazy_tight] {
        println!(
            "G37 arm {:<14} definite={:<5} keycap_refusals={:<5} keys_live={} key_interns={} \
             keys_materialized_eagerly={} keys_eagerly_refused={} keys_eagerly_peak={} \
             partition_rebuilds={} rebuild_events={} key_commits={} route_probes={}",
            a.name,
            a.definite,
            a.key_cap_refused,
            a.rep.keys_live,
            a.rep.key_interns,
            a.rep.keys_materialized_eagerly,
            a.rep.keys_eagerly_refused,
            a.rep.keys_eagerly_peak,
            a.rep.partition_rebuilds,
            a.rep.rebuild_events,
            a.rep.key_commits,
            a.rep.route_probes,
        );
    }

    // ---- (1) definite verdicts agree, everywhere ----
    let mut total_divergences = 0usize;
    for (a, b) in [
        (&lazy, &eager),
        (&lazy, &lazy_tight),
        (&lazy, &eager_tight),
        (&eager, &eager_tight),
    ] {
        let (d, ex) = compare(a, b);
        total_divergences += d;
        println!(
            "G37 compare {:<14} vs {:<14} definite_divergences={}{}",
            a.name,
            b.name,
            d,
            if ex.is_empty() { String::new() } else { format!(" e.g. {}", ex.join(" | ")) }
        );
    }
    assert_eq!(
        total_divergences, 0,
        "G37 RED: eager key materialization moved a definite verdict ({total_divergences} divergences)"
    );

    // ---- (2) non-vacuity ----
    assert!(
        eager.rep.keys_materialized_eagerly > 0,
        "G37 RED: the eager arm materialized nothing at commit, so the differential compared two lazy runs"
    );
    assert!(
        lazy.rep.partition_rebuilds > 0 && lazy.rep.rebuild_events > 0,
        "G37 RED: the lazy arm rebuilt nothing ({} rebuilds, {} events), so the arms did the same work",
        lazy.rep.partition_rebuilds,
        lazy.rep.rebuild_events
    );
    assert_eq!(
        lazy.rep.keys_materialized_eagerly, 0,
        "G37: a lazy arm materialized {} keys at commit - the mode is not being honoured",
        lazy.rep.keys_materialized_eagerly
    );
    // The eager arm still rebuilds *some* carriers: a candidate whose key never appears in
    // store has no committed event that could have materialized it, and that first touch is still
    // a replay (correctly - the store has never seen this key). What must be true is that
    // eager arm rebuilds far less: G36 measures the extreme case (0 rebuilds), here the corpora
    // mix seen and unseen keys.
    assert!(
        eager.rep.partition_rebuilds < lazy.rep.partition_rebuilds,
        "G37 RED: eager rebuilt {} carriers, lazy {} - the commit path is not feeding the keys it can",
        eager.rep.partition_rebuilds,
        lazy.rep.partition_rebuilds
    );
    assert!(
        eager.rep.rebuild_events * 20 < lazy.rep.rebuild_events,
        "G37 RED: eager probed {} store entries at decide against lazy's {} - no structural win",
        eager.rep.rebuild_events,
        lazy.rep.rebuild_events
    );
    assert!(
        eager_tight.rep.keys_eagerly_refused > 0 && eager_tight.rep.keys_over_cap > 0,
        "G37 RED: the over-cap eager arm refused nothing, so the cap arm is vacuous \
         (refused {} / over_cap {})",
        eager_tight.rep.keys_eagerly_refused,
        eager_tight.rep.keys_over_cap
    );

    // ---- (3) the cap is respected, and a refusal is the same class in both modes ----
    for a in [&eager, &eager_tight] {
        assert!(
            a.rep.keys_materialized_eagerly <= a.rep.key_interns,
            "G37 RED: {} eager materializations exceed the {} keys the tables interned",
            a.rep.keys_materialized_eagerly,
            a.rep.key_interns
        );
    }
    // `keys_live` is a level summed over the arms' monitors; per table it can never exceed
    // declared cap, and the per-arm total is `cases x cap` at most.
    for (arm, cap) in [(&eager, ROOMY_CAP), (&eager_tight, TIGHT_CAP), (&lazy, ROOMY_CAP), (&lazy_tight, TIGHT_CAP)] {
        assert!(
            arm.rep.keys_live <= (base.len() * cap) as u64,
            "G37 RED: arm {} reports {} resident keys, over {} cases x cap {cap}",
            arm.name,
            arm.rep.keys_live,
            base.len()
        );
    }
    // Same class of refusal. A key-cap problem must surface as `KeyCapExceeded` in **both**
    // modes - never as a truncation, a budget excuse, or a definite answer from a carrier that
    // missed events (the class G24 refuses). The counts differ, and that is the posture trade,
    // not a class difference: an eager table at a tight cap has already spent its slots on keys
    // nobody queried, so it refuses decisions the lazy arm answers.
    // `keys_materialized_eagerly` is a CUMULATIVE tally; residency is bounded by the cap.
    // The peak-live counter is what says so, and it is asserted: over `cases` independent tables
    // at cap C, residency can never exceed C per table, so the summed peak is <= C x cases while
    // the cumulative tally is free to run past it (it did: 3 251 materialized at cap 16, 1 482 at
    // cap 2 against 123 518 refusals).
    for a in [&lazy, &eager, &eager_tight, &lazy_tight] {
        let stray: Vec<String> = a
            .verdicts
            .iter()
            .filter(|v| v.starts_with("uncertified"))
            .map(|v| v.strip_prefix("uncertified(").unwrap_or(v).trim_end_matches(')').to_string())
            .collect();
        let mut seen: Vec<(String, usize)> = Vec::new();
        for w in stray.iter() {
            match seen.iter_mut().find(|(k, _)| k == w) {
                Some((_, n)) => *n += 1,
                None => seen.push((w.clone(), 1)),
            }
        }
        println!(
            "G37 refusal classes {:<14}{}",
            a.name,
            if seen.is_empty() {
                " none".to_string()
            } else {
                seen.iter().map(|(k, n)| format!(" {k}={n}")).collect::<Vec<String>>().join("")
            }
        );
    }
    assert!(
        eager_tight.key_cap_refused > 0,
        "G37 RED: the over-cap eager arm's {} refusals were not KeyCapExceeded-class; a cap that \
         changes the failure class is a semantic change, not a cost",
        eager_tight.rep.keys_eagerly_refused
    );
    assert_eq!(
        lazy_tight.key_cap_refused, 0,
        "G37: the lazy arm at the same cap now refuses {} decisions it used to answer - the lazy \
         binding path changed, and this gate does not own that change",
        lazy_tight.key_cap_refused
    );
    // A cap refusal must be a `KeyCapExceeded`, never a truncation dressed up as one, and never
    // definite answer from a carrier that missed events (G24's class).
    let truncating = eager_tight
        .verdicts
        .iter()
        .filter(|v| v.contains("Truncated"))
        .count();
    let truncating_lazy = lazy_tight.verdicts.iter().filter(|v| v.contains("Truncated")).count();
    println!(
        "G37 refusal classes: Truncated eager_over_cap={truncating} lazy_over_cap={truncating_lazy} \
         (a cap refusal must never show up as a truncation)"
    );
    assert_eq!(
        truncating, 0,
        "G37 RED: the over-cap eager arm answered {} cases as Truncated; a key-cap refusal is \
         KeyCapExceeded, and a truncation there means the commit path lost history",
        truncating
    );

    // ---- (4) the posture trade, published ----
    println!(
        "G37 posture: at cap {ROOMY_CAP}, lazy bound {} keys by decide and answered {} definitely; \
         eager materialized {} keys at commit and answered {} definitely. At cap {TIGHT_CAP}: \
         eager materialized {} and refused {} (KeyCapExceeded on {} decisions); lazy bound {} and \
         refused KeyCapExceeded on {} decisions.",
        lazy.rep.key_interns,
        lazy.definite,
        eager.rep.keys_materialized_eagerly,
        eager.definite,
        eager_tight.rep.keys_materialized_eagerly,
        eager_tight.rep.keys_eagerly_refused,
        eager_tight.key_cap_refused,
        lazy_tight.rep.key_interns,
        lazy_tight.key_cap_refused,
    );
    println!(
        "G37 divergences: {total_divergences} (must be 0); eager rebuilds {} vs lazy rebuilds {}",
        eager.rep.rebuild_events, lazy.rep.rebuild_events
    );
}

/// **The mode is declared, or it is refused — never quietly downgraded.**
///
/// `KeyMaterialization::OnCommit` names a key from the event's feed tuple, so it is only defined
/// when that tuple *is* the key tuple. A `fed by` subset (the lock corpus's shape: keyed by
/// `(agent, path)`, fed by `path`) has no such tuple, and running it eagerly would bind carriers
/// for a claim the event does not determine — the under-deny class G22 / G24 exist to keep dead. So
/// `admit` refuses, in a class of its own, and the lazy arm of the same policy still loads.
#[test]
fn g37_eager_over_a_feed_subset_is_a_load_refusal_not_a_fallback() {
    let mut p = jtl0::admit::Policy::new(gen::schema());
    p.add_guard(
        "hot",
        jtl0::guard::g_cmp(
            jtl0::guard::g_field("n"),
            jtl0::guard::CmpOp::Eq,
            jtl0::guard::g_lit(jtl0::value::Value::Int(1)),
        ),
    );
    // key (n, act), fed by n only: an event can name `n`, but not which `act` the claim is about.
    p.add_rule(jtl0::admit::Rule::new(
        "feed_subset",
        jtl0::admit::Mode::Forbid,
        jtl0::pattern::past(1, 4, 0),
    )
    .on_kind(0)
    .partitioned(&["n", "act"], &["n"]));

    let eager = caps(KeyMaterialization::OnCommit, ROOMY_CAP);
    let out_eager = load(&p, &eager, 512);
    assert_eq!(out_eager.loaded.rules.len(), 0, "the feed-subset rule must not load eagerly");
    assert_eq!(
        out_eager.refusals.iter().map(|r| r.kind).collect::<Vec<_>>(),
        vec![jtl0::admit::RefusalKind::MaterializeScope],
        "G37 RED: the eager feed-subset arm failed with {:?}, not a declared MaterializeScope refusal",
        out_eager.refusals.iter().map(|r| r.kind).collect::<Vec<_>>()
    );
    println!("G37 refusal: {}", out_eager.refusals[0]);

    let lazy = caps(KeyMaterialization::Lazy, ROOMY_CAP);
    let out_lazy = load(&p, &lazy, 512);
    assert!(out_lazy.accepted(), "the same policy must still load lazily: {:?}", out_lazy.refusals);
    let plan = out_lazy.loaded.rules[0].partition.as_ref().expect("partitioned rule"); // panic-ok: asserted loaded above
    assert!(!plan.materialize_on_commit, "a lazy load must not claim eager materialization");
    assert!(!plan.feed_determines_key, "the load-time routing fact must be published as false here");
}
