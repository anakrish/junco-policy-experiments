// Copyright (c) Microsoft Corporation.
// Licensed under the MIT License.

//! **GATE G50 — a declared cap must predict the engine's real ceiling.**
//!
//! The central admissibility rule of this kernel is that a bound is **declared at load, priced
//! at load, and the runtime never discovers a limit the loader did not already know**
//! (`predicted == measured == held`; exceeding a bound produces a refusal or an
//! `Uncertified` that *names the bound*, never a degraded answer the caller finds mid-run).
//!
//! An external measurement lane broke that rule and this kernel's own gates could not see
//! it: a policy declaring
//! `max_keys_per_rule = 65 649` for an eager (`OnCommit`) rule **loads** — the loader prices that
//! declaration against `max_state_bytes_per_rule` and against the *transient* tuple demand
//! `max_route_copy_bytes` — and then the runtime binds only **16 384** keys and answers
//! `Uncertified(KeyCapExceeded)` for every key above it: `keys_materialized_eagerly = 16 384`,
//! `keys_over_cap = 49 217`, `uncertified_key_cap = 32`, 32 of 48 candidate parities degraded.
//! A cap whose effective value is 4x smaller than the number the loader validated is not
//! bound.
//!
//! The arithmetic of the defect, which is what this gate exists to make impossible
//!
//! | number | where it comes from |
//! |---|---|
//! | declared `max_keys_per_rule` | 65 649, the caller's number |
//! | carrier reserve the loader charges | `key_cap x 57 B = 3 741 993 B` (`state_bytes_predicted`) |
//! | eager key-table ceiling | `key_cap x 248 B = 16 279 176 B` (`key_table_reserve_bytes`) |
//! | **retained** route / coordinate tuples the tables will hold | `key_cap x (feed 1 + key 1) x 32 B = 4 201 536 B` (`route_copy_reserve_bytes`) |
//! | declared `max_route_copy_bytes` | **1 048 576 B** — the default, priced only for the *transient* half |
//! | effective key ceiling the runtime can honour | `1 048 576 / 64 = ` **16 384** |
//!
//! `admit` never compared that last row against anything; `CopyLedger::take` enforces it at every
//! bind (`partition::CopyLedger`), so the runtime knew the ceiling and the loader did not.
//!
//! Arms
//!
//! 1. **declared vs effective, side by side.** The frame's own shape (`refund_stream`: exact
//!    routing, one key coordinate, 65 537 fresh rids). The load must **refuse** a declared
//!    `max_keys_per_rule` above the effective ceiling, naming declared / predicted / cap and
//!    rewrite that fits. If the load accepts — the pre-fix behaviour, and the behaviour of
//!    `fault-declared-capacity` control — the arm drives the shape and publishes the runtime
//!    counters next to the declared number, then goes red with the mismatch. That red is
//!    named control: it never stops describing the defect it was written against.
//! 2. **the runtime invariant.** For an **admitted** policy the runtime must never discover
//!    key limit: `keys_over_cap == 0`, `route_copy_refused == 0`, `keys_eagerly_refused == 0`,
//!    `uncertified_key_cap == 0`, all published in raw bytes and counts at the frame's 65 536-key
//!    shape — and the *declared* key cap must still be honoured exactly when the demand exceeds
//!    it (declare 8, demand 12: exactly 4 refusals, class `KeyCapExceeded`). A refusal at a bound
//!    the caller declared is fine; a refusal at a bound nobody declared is this defect.
//! 3. **the whole cap class.** Every `Caps` field whose runtime behaviour could diverge from what
//!    `admit` priced, with the load-time number and the runtime counter printed side by side
//!    the eager key table, the declared key cap, `uncertified_key_cap`,
//!    window / horizon interplay, the field pool, the step meter against probe work, the span bound
//!    against new keys, and the tuple / arena / intern / queue / payload caps.

use jtl0::admit::{load, Caps, KeyMaterialization};
use jtl0::eval::{Monitor, Verdict};
use jtl0::parse::parse_policy;
use jtl0::report::Report;
use jtl0::state::reserve_eager_key_table_bytes;
use jtl0::store::Store;
use jtl0::value::{Schema, TextIntern, Value};

/// The refund-stream window: non-binding at these shapes,
/// declared so the carrier is a delay line rather than a whole-store ring.
const WINDOW: usize = 8;
/// The frame's declared key count at the 65 537-event arm, and the store size it drives.
const FRAME_DECLARED_KEYS: usize = 65_649;
const FRAME_EVENTS: usize = 65_537;
/// The capacity ladder the docs publish: the frame's shapes plus the two powers of two that
/// straddle the effective eager ceiling at the default `max_route_copy_bytes`.
const LADDER: [usize; 4] = [1_025, 4_096, 16_384, 65_536];
/// One key coordinate (`partition by rid`), one feed coordinate (exact routing).
const KEY_ARITY: usize = 1;
const FEED_ARITY: usize = 1;
/// The declared default that carries the defect: `admit::DEFAULT_MAX_ROUTE_COPY_BYTES`.
const ROUTE_COPY_DEFAULT: usize = 1_048_576;

const APPROVE: i64 = 1;
const REFUND: i64 = 2;

/// The frame's policy, verbatim in shape: one `require` rule keyed on the refund id, exact
/// routing (`partition by rid`, no `fed by`), which is also what makes `OnCommit` legal.
fn refund_policy() -> String {
    format!(
        "event approve(rid: int, action: int)\n\
         event refund(rid: int, action: int)\n\
         guard approved {{ action == {APPROVE} }}\n\
         guard no_revocation {{ !(action == 3) }}\n\
         require refund_needs_approval on refund partition by rid horizon {} \
         no_revocation since[0..{WINDOW}] approved ;\n",
        WINDOW + 1
    )
}

/// The caps the frame's harness declares, widened only where the frame widened them
/// (`max_state_bytes_per_rule` 8 MB -> 64 MB at the ladder), so the only thing under test is
/// the term the loader never priced.
fn frame_caps(key_cap: usize, route_copy_bytes: usize, mode: KeyMaterialization) -> Caps {
    Caps {
        max_window: WINDOW,
        max_horizon: FRAME_EVENTS + 2 * 64 + 64,
        max_keys_per_rule: key_cap,
        // The ladder here goes to `max_keys_per_rule = 65 649` on purpose - that is the declared
        // number whose route-copy incoherence this gate catches. Lift the per-event commit budget by
        // name so this arm keeps testing the ceiling it names; the per-event law belongs to
        // `Caps::max_commit_steps_per_event` (gate `tests/fault_feed_fanout`).
        max_commit_steps_per_event: usize::MAX,
        max_state_bytes_per_rule: 64_000_000,
        max_state_bytes_total: 64_000_000,
        max_route_copy_bytes: route_copy_bytes,
        // The frame's shape is 65 568 keys in one table, and the loader already charges the eager
        // key table at `key_cap x 248 B` (`key_table_reserve_bytes`, the number this gate's own header
        // names). The per-table key-content ceiling is that same promise, so the frame declares it
        // equal to what the loader charged: leaving it at the 1 MiB default would be the incoherence
        // this gate exists to catch - a policy whose per-rule caps admit 65 568 keys while its
        // key-table ceiling holds 13 797 of them.
        max_key_table_bytes: jtl0::state::reserve_eager_key_table_bytes(key_cap, KEY_ARITY),
        key_materialization: mode,
        ..Caps::default()
    }
}

fn mk(schema: &Schema, kind: &str, rid: i64, action: i64) -> jtl0::value::Event {
    schema
        .build_event(
            kind,
            &[("rid", Value::Int(rid)), ("action", Value::Int(action))],
        )
        .expect("G50 fixture event") // panic-ok: fixture
}

/// The frame's drive: `n_events` approvals for rids `0..n_events`, one commit pass, then one
/// decision per fresh rid above the store's key range (the abandoned-query shape).
/// Returns `(verdict classes, the counters the defect is visible in)`.
struct Drive {

    queries: usize,
    definite_deny: usize,
    uncertified_key_cap: usize,
    rep: Report,
    keys_live: usize,
    key_table_held: usize,
    state_held: usize,
}

fn drive(
    loaded: &jtl0::admit::LoadedPolicy,
    schema: &Schema,
    n_events: usize,
    queries: usize,
    budget: usize,
) -> Drive {
    let horizon = n_events + 2 * 64 + 64;
    let mut store = Store::with_reserve(horizon, n_events);
    for rid in 0..n_events as i64 {
        let e = mk(schema, "approve", rid, APPROVE);
        match store.append(schema, &e) {
            Ok(_) => {},
            Err(u) => panic!("G50 fixture: append refused at {rid}: {u:?}"), // panic-ok: fixture
        }
    }
    let mut mon = Monitor::new(loaded);
    let mut rep = Report::new();
    mon.commit(loaded, &store, &mut rep);
    let mut definite_deny = 0usize;
    let mut uncertified_key_cap = 0usize;
    for off in 0..queries as i64 {
        let c = mk(schema, "refund", n_events as i64 + off, REFUND);
        let v = mon.decide(loaded, &store, "refund_needs_approval", &c, budget, &mut rep);
        match &v {
            Verdict::Deny(_) => definite_deny += 1,
            Verdict::Uncertified(u) => {
                if u.why == jtl0::eval::UncertifiedWhy::KeyCapExceeded {
                    uncertified_key_cap += 1;
                }
            },
            Verdict::Allow => {},
        }
    }
    let d = Drive {

        queries,
        definite_deny,
        uncertified_key_cap,
        keys_live: rep.keys_live as usize,
        key_table_held: mon.key_table_bytes(),
        state_held: mon.measured_state_bytes(),
        rep,
    };
    d
}

/// One published row of the capacity ladder: what the loader declares, what it predicts, what
/// the run holds. Every number is raw bytes; nothing here is a stopwatch.
fn publish_ladder_row(
    tag: &str,
    mode: KeyMaterialization,
    key_cap: usize,
    out: &jtl0::admit::LoadOutcome,
    d: Option<&Drive>,
) {
    let p = out
        .loaded
        .rules
        .first()
        .and_then(|r| r.partition.as_ref())
        .map(|pl| pl.per_key_reserve)
        .unwrap_or(0);
    let retained_tuples = jtl0::partition::route_copy_reserve_bytes(key_cap, FEED_ARITY, KEY_ARITY);
    println!(
        "G50 tag=ladder arm={tag} posture={} declared_keys={} admitted={} refusals={} per_key={} B \
         carrier_reserve={} B key_table_reserve={} B route_copy_reserve={} B route_copy_cap={} B \
         effective_route_copy_keys={} {}",
        if mode == KeyMaterialization::OnCommit { "OnCommit" } else { "Lazy" },
        key_cap,
        out.accepted(),
        out.refusals.len(),
        p,
        out.report.state_bytes_predicted,
        out.report.key_table_reserve_bytes,
        out.report.route_copy_reserve_bytes,
        out.report.max_route_copy_bytes,
        out.report.max_route_copy_bytes / ((FEED_ARITY + KEY_ARITY) * jtl0::partition::VALUE_BYTES),
        match d {
            None => "drive=no".to_string(),
            Some(d) => format!(
                "drive=keys_live={} keys_materialized_eagerly={} keys_eagerly_peak={} \
                 keys_over_cap={} route_copy_refused={} keys_eagerly_refused={} \
                 uncertified_key_cap={} deny={} key_table_held={} state_held={}",
                d.keys_live,
                d.rep.keys_materialized_eagerly,
                d.rep.keys_eagerly_peak,
                d.rep.keys_over_cap,
                d.rep.route_copy_refused,
                d.rep.keys_eagerly_refused,
                d.uncertified_key_cap,
                d.definite_deny,
                d.key_table_held,
                d.state_held,
            ),
        },
    );
    let _ = retained_tuples;
}

#[test]
fn g50_eager_capacity_honesty_declared_ceiling_is_refused_at_load() {
    let mut intern = TextIntern::new();
    let parsed = parse_policy(&refund_policy(), &mut intern).expect("parses"); // panic-ok: fixture
    let schema = parsed.policy.schema.clone();

    // (1) The frame's declaration, with the default route-copy cap. `admit` prices the carrier
    //     reserve and the eager key-table ceiling against `max_state_bytes_per_rule`
    //     (65 649 x 57 B + 65 649 x 248 B = 20 021 169 B, which the frame's 64 MB cap admits)
    //     it prices the *transient* tuple demand of `max_route_copy_bytes`. It does not price
    //     **retained** half, and that half is the ceiling the runtime enforces.
    let caps = frame_caps(FRAME_DECLARED_KEYS, ROUTE_COPY_DEFAULT, KeyMaterialization::OnCommit);
    let out = load(&parsed.policy, &caps, caps.max_horizon);
    let retained = out.report.route_copy_reserve_bytes;
    let effective = caps.max_route_copy_bytes / ((FEED_ARITY + KEY_ARITY) * jtl0::partition::VALUE_BYTES);
    println!(
        "G50 tag=declared_vs_effective declared_max_keys_per_rule={} \
         carrier_reserve={} B key_table_reserve={} B route_copy_reserve_retained={} B \
         declared_max_route_copy_bytes={} B effective_key_ceiling={} B/keys \
         state_cap={} B admitted={} refusals={}",
        caps.max_keys_per_rule,
        out.report.state_bytes_predicted,
        out.report.key_table_reserve_bytes,
        retained,
        caps.max_route_copy_bytes,
        effective,
        caps.max_state_bytes_per_rule,
        out.accepted(),
        out.refusals.len(),
    );

    if out.accepted() {
        // The pre-fix path, kept as the named control (and the path `fault-declared-capacity`
        // restores): the loader believes 65 649 keys are supported, so drive the shape and show
        // what the engine actually does with that belief.
        let d = drive(&out.loaded, &schema, FRAME_EVENTS, 32, 4_096);
        println!(
            "G50 tag=declared_vs_effective RUNTIME events_committed={} keys_materialized_eagerly={} \
             keys_eagerly_peak={} keys_over_cap={} route_copy_refused={} keys_eagerly_refused={} \
             uncertified_key_cap={} definite_deny_of_{} key_table_held={} B key_table_declared={} B",
            FRAME_EVENTS,
            d.rep.keys_materialized_eagerly,
            d.rep.keys_eagerly_peak,
            d.rep.keys_over_cap,
            d.rep.route_copy_refused,
            d.rep.keys_eagerly_refused,
            d.uncertified_key_cap,
            d.queries,
            d.key_table_held,
            out.report.key_table_reserve_bytes,
        );
        panic!(
            "G50 RED: `admit` admitted a policy declaring max_keys_per_rule={} while the runtime \
             ceiling the tables enforce is {} keys (retained route/coordinate tuples {} B > \
             declared max_route_copy_bytes={} B). The drive then reported keys_over_cap={} and \
             uncertified_key_cap={}: the engine discovered a bound the loader had never priced. \
             Fix: price the retained half at load and refuse, naming the raise that fits.",
            FRAME_DECLARED_KEYS,
            effective,
            retained,
            caps.max_route_copy_bytes,
            d.rep.keys_over_cap,
            d.uncertified_key_cap,
        );
    }

    // (2) The fixed path: one refusal, and it names all four numbers plus the rewrite that fits.
    assert_eq!(out.refusals.len(), 1, "G50: expected exactly one refusal"); // panic-ok: gate assertion
    let r = &out.refusals[0];
    assert_eq!(r.kind, jtl0::admit::RefusalKind::TooManyKeys, "G50: wrong refusal kind"); // panic-ok: gate assertion
    let text = format!("{r}");
    for probe in [
        &FRAME_DECLARED_KEYS.to_string(),
        &effective.to_string(),
        &retained.to_string(),
        &caps.max_route_copy_bytes.to_string(),
    ] {
        assert!(text.contains(probe), "G50: refusal does not name {probe}: {text}"); // panic-ok: gate assertion
    }
    assert!(
        text.contains("max_route_copy_bytes") || text.contains("MAX_ROUTE_COPY_BYTES"),
        "G50: the refusal does not name the cap that binds: {text}"
    ); // panic-ok: gate assertion

    // (3) The rewrite is priced, not guessed: take the number the checker printed, re-admit with
    //     it, and confirm one byte less still refuses. This is the `WindowOverflow` pattern.
    let rewrite = r
        .candidate_rewrites
        .iter()
        .find_map(|s| {
            s.split(|c: char| !c.is_ascii_digit())
                .find(|t| !t.is_empty() && t.parse::<usize>().is_ok())
                .and_then(|t| t.parse::<usize>().ok())
        })
        .expect("G50: the refusal printed no numeric rewrite"); // panic-ok: gate assertion
    println!("G50 tag=rewrite priced_max_route_copy_bytes={rewrite}");
    let raised = frame_caps(FRAME_DECLARED_KEYS, rewrite, KeyMaterialization::OnCommit);
    let ok = load(&parsed.policy, &raised, raised.max_horizon);
    assert!(ok.accepted(), "G50: the printed rewrite does not admit: {:?}", ok.refusals); // panic-ok: gate assertion
    let short = frame_caps(FRAME_DECLARED_KEYS, rewrite - 1, KeyMaterialization::OnCommit);
    let still = load(&parsed.policy, &short, short.max_horizon);
    assert_eq!(still.refusals.len(), 1, "G50: the printed ceiling is not the exact one"); // panic-ok: gate assertion
    println!(
        "G50 tag=refusal kind={:?} text={text}",
        r.kind
    );
}

#[test]
fn g50_eager_capacity_honesty_admitted_policy_reports_no_keys_over_cap() {
    let mut intern = TextIntern::new();
    let parsed = parse_policy(&refund_policy(), &mut intern).expect("parses"); // panic-ok: fixture
    let schema = parsed.policy.schema.clone();

    // The capacity ladder, both postures, at the default declared route-copy ceiling. Admission
    // is the loader's prediction; the counters are the runtime's. They must agree.
    for mode in [KeyMaterialization::Lazy, KeyMaterialization::OnCommit] {
        for keys in LADDER {
            let caps = frame_caps(keys, ROUTE_COPY_DEFAULT, mode);
            let out = load(&parsed.policy, &caps, caps.max_horizon);
            let should_admit = keys * (FEED_ARITY + KEY_ARITY) * jtl0::partition::VALUE_BYTES
                <= caps.max_route_copy_bytes;
            publish_ladder_row("default_route_copy_cap", mode, keys, &out, None);
            assert_eq!(
                out.accepted(),
                should_admit,
                "G50: admission for {} keys at posture {mode:?} did not follow the declared \
                 route-copy ceiling",
                keys
            ); // panic-ok: gate assertion
            if !out.accepted() {
                // A refusal must say so at load, with the number that fits.
                let t = format!("{}", out.refusals[0]);
                assert!(
                    t.contains(&keys.to_string()) && t.contains(&ROUTE_COPY_DEFAULT.to_string()),
                    "G50: the {}-key refusal does not name declared vs cap: {t}",
                    keys
                ); // panic-ok: gate assertion
            }
        }
    }

    // The frame's shape at a ceiling the loader raised: 65 536 committed keys **plus** the 32
    // fresh-key queries, all inside the declared cap, admitted — and the runtime reports **no**
    // capacity discovery at all.
    let events = 65_536usize;
    let queries = 32usize;
    let keys = events + queries;
    let need = keys * (FEED_ARITY + KEY_ARITY) * jtl0::partition::VALUE_BYTES;
    let caps = frame_caps(keys, need, KeyMaterialization::OnCommit);
    let out = load(&parsed.policy, &caps, caps.max_horizon);
    assert!(out.accepted(), "G50: a priced-in ceiling still refused: {:?}", out.refusals); // panic-ok: gate assertion
    let d = drive(&out.loaded, &schema, events, queries, 4_096);
    publish_ladder_row("raised_route_copy_cap", KeyMaterialization::OnCommit, keys, &out, Some(&d));
    assert_eq!(d.rep.keys_materialized_eagerly, events as u64, "G50: eager binding fell short"); // panic-ok: gate assertion
    assert_eq!(d.rep.keys_eagerly_peak, events as u64, "G50: peak residency != the committed keys"); // panic-ok: gate assertion
    assert_eq!(d.keys_live, keys, "G50: the 32 queried keys never became resident"); // panic-ok: gate assertion
    assert_eq!(d.rep.keys_over_cap, 0, "G50: an admitted policy discovered a key cap"); // panic-ok: gate assertion
    assert_eq!(d.rep.route_copy_refused, 0, "G50: an admitted policy refused tuple copies"); // panic-ok: gate assertion
    assert_eq!(d.rep.keys_eagerly_refused, 0, "G50: the eager path refused a bind the loader priced"); // panic-ok: gate assertion
    assert_eq!(d.uncertified_key_cap, 0, "G50: a key-cap Uncertified leaked into an admitted run"); // panic-ok: gate assertion
    assert_eq!(d.definite_deny, queries, "G50: the 32 fresh-key parities are not all definite denials"); // panic-ok: gate assertion
    // The published ceiling is the declared cap: nothing hidden is left for the runtime to find.
    assert_eq!(out.report.key_ceiling_declared, keys, "G50: published declared ceiling is wrong"); // panic-ok: gate assertion
    assert!(
        out.report.key_ceiling_effective >= keys && out.report.key_ceiling_by_route_copy >= keys,
        "G50: effective ceiling {} / route-copy term {} below the declared {keys}",
        out.report.key_ceiling_effective,
        out.report.key_ceiling_by_route_copy,
    ); // panic-ok: gate assertion
    println!(
        "G50 tag=ceilings declared={} effective={} by_route_copy={} by_state_bytes={}",
        out.report.key_ceiling_declared,
        out.report.key_ceiling_effective,
        out.report.key_ceiling_by_route_copy,
        out.report.key_ceiling_by_state_bytes,
    );
    // predicted == measured == held, in raw bytes, for everything this shape touches.
    assert_eq!(
        out.report.state_bytes_predicted, out.report.state_bytes_measured,
        "G50: carrier reserve predicted/measured drifted"
    ); // panic-ok: gate assertion
    assert_eq!(
        d.state_held as u64, out.report.state_bytes_measured,
        "G50: the monitor holds {} B, the loader measured {} B",
        d.state_held, out.report.state_bytes_measured
    ); // panic-ok: gate assertion
    assert_eq!(
        out.report.route_copy_reserve_bytes,
        d.rep.route_copy_bytes_measured,
        "G50: retained tuple demand predicted {} B, measured {} B",
        out.report.route_copy_reserve_bytes,
        d.rep.route_copy_bytes_measured
    ); // panic-ok: gate assertion
    assert_eq!(
        d.rep.route_copy_bytes_measured,
        d.rep.route_copy_bytes_held,
        "G50: route-copy measured {} B != held {} B",
        d.rep.route_copy_bytes_measured,
        d.rep.route_copy_bytes_held
    ); // panic-ok: gate assertion
    assert!(
        d.key_table_held as u64 <= out.report.key_table_reserve_bytes,
        "G50: key table holds {} B over the declared eager ceiling {} B",
        d.key_table_held,
        out.report.key_table_reserve_bytes
    ); // panic-ok: gate assertion
    println!(
        "G50 tag=bytes_65_536 predicted={} B measured={} B held={} B route_copy(predicted={} B \
         measured={} B held={} B peak={} B total={} B) key_table(declared={} B held={} B)",
        out.report.state_bytes_predicted,
        out.report.state_bytes_measured,
        d.state_held,
        out.report.route_copy_reserve_bytes,
        d.rep.route_copy_bytes_measured,
        d.rep.route_copy_bytes_held,
        d.rep.route_copy_peak,
        d.rep.route_copy_bytes_total,
        out.report.key_table_reserve_bytes,
        d.key_table_held,
    );
    // The declared per-key numbers the docs publish: the frame quotes 57 B carrier + 248 B key
    // table + 64 B tuples per key.
    let per_key = out
        .loaded
        .rules
        .first()
        .and_then(|r| r.partition.as_ref())
        .map(|pl| pl.per_key_reserve)
        .unwrap_or(0);
    let per_key_table =
        reserve_eager_key_table_bytes(keys, KEY_ARITY) as u64 / keys as u64;
    let per_key_tuples = (FEED_ARITY + KEY_ARITY) * jtl0::partition::VALUE_BYTES;
    println!(
        "G50 tag=per_key_bytes carrier={per_key} B key_table={per_key_table} B tuples={per_key_tuples} B total={} B",
        per_key + per_key_table as usize + per_key_tuples
    );

    // A **declared** cap is still a cap: declare 8 keys (inside every ceiling), demand 12. The
    // runtime must refuse at exactly 8 and name the bound the caller declared.
    let mut small = frame_caps(8, ROUTE_COPY_DEFAULT, KeyMaterialization::OnCommit);
    // with the exact-scan fallback armed (its default), the 4 queries above the declared cap
    // are ANSWERED from the retained store rather than refused, and `definite_deny` would be 4
    // correct, because the scan recomputes the carrier exactly; see gate G55. This arm is about
    // *declared* ceiling with no second tier, so it pins the fallback disarmed.
    small.max_fallback_scan_bytes_per_rule = 0;
    let out2 = load(&parsed.policy, &small, 8 + 256);
    assert!(out2.accepted(), "G50: the 8-key policy was refused: {:?}", out2.refusals); // panic-ok: gate assertion
    let d2 = drive(&out2.loaded, &schema, 12, 4, 4_096);
    println!(
        "G50 tag=declared_cap keys_cap=8 demanded=12+4 keys_materialized_eagerly={} \
         keys_over_cap={} keys_eagerly_refused={} uncertified_key_cap={} definite_deny={}",
        d2.rep.keys_materialized_eagerly,
        d2.rep.keys_over_cap,
        d2.rep.keys_eagerly_refused,
        d2.uncertified_key_cap,
        d2.definite_deny,
    );
    assert_eq!(d2.rep.keys_materialized_eagerly, 8, "G50: the declared cap was not honoured"); // panic-ok: gate assertion
    assert_eq!(d2.rep.keys_eagerly_refused, 4, "G50: the 4 commits above the declared cap were not each refused"); // panic-ok: gate assertion
    assert!(d2.rep.keys_over_cap >= 1, "G50: a declared-cap overflow went uncounted"); // panic-ok: gate assertion
    assert_eq!(d2.uncertified_key_cap, 4, "G50: not every query above the declared cap answered KeyCapExceeded"); // panic-ok: gate assertion
    assert_eq!(d2.definite_deny, 0, "G50: a non-resident key answered definitely — that is the defect class this arm exists for"); // panic-ok: gate assertion
}

#[test]
fn g50_eager_capacity_honesty_cap_class_table_is_priced_at_load() {
    let mut intern = TextIntern::new();
    let parsed = parse_policy(&refund_policy(), &mut intern).expect("parses"); // panic-ok: fixture
    let schema = parsed.policy.schema.clone();
    let horizon = 2_048usize;

    // Row: `max_window` vs `store_horizon` and the rule's declared horizon (: raising
    // window alone gave refusals until the horizon moved too). Both are load-time numbers,
    // the loader prices both, so the divergence is priced, never runtime-discovered.
    let wide = 86_400usize;
    let wide_body = |horizon: usize| -> String {
        format!(
            "event approve(rid: int, action: int)\n\
             event refund(rid: int, action: int)\n\
             guard approved {{ action == {APPROVE} }}\n\
             guard no_revocation {{ !(action == 3) }}\n\
             require refund_needs_approval on refund partition by rid horizon {horizon} \
             no_revocation since[0..{wide}] approved ;\n"
        )
    };
    let only_window = Caps {
        max_window: wide,
        max_horizon: horizon,
        max_keys_per_rule: 64,
        ..frame_caps(64, ROUTE_COPY_DEFAULT, KeyMaterialization::Lazy)
    };
    let both = Caps {
        max_window: wide,
        max_horizon: wide + 1,
        max_keys_per_rule: 64,
        ..frame_caps(64, ROUTE_COPY_DEFAULT, KeyMaterialization::Lazy)
    };
    let mut intern2 = TextIntern::new();
    let small_h = parse_policy(&wide_body(9), &mut intern2).expect("parses small-horizon"); // panic-ok: fixture
    let r_window = load(&small_h.policy, &only_window, horizon);
    let mut intern3 = TextIntern::new();
    let big_h = parse_policy(&wide_body(wide + 1), &mut intern3).expect("parses wide-horizon"); // panic-ok: fixture
    let r_both = load(&big_h.policy, &both, wide + 1);
    println!(
        "G50 tag=class_window_horizon window={wide} policy_horizon=9 caps_horizon={horizon} \
         refusals={} kinds={:?} || policy_horizon={} caps_horizon={} refusals={} first={}",
        r_window.refusals.len(),
        r_window.refusals.iter().map(|x| x.kind).collect::<Vec<_>>(),
        wide + 1,
        wide + 1,
        r_both.refusals.len(),
        r_both.refusals.first().map(|x| format!("{x}")).unwrap_or_default(),
    );
    assert!(
        !r_window.accepted(),
        "G50: raising only `max_window` loaded a rule whose span the horizon cannot serve"
    ); // panic-ok: gate assertion
    assert!(r_both.accepted(), "G50: raising window and horizon together still refused: {:?}", r_both.refusals); // panic-ok: gate assertion

    // Row: the step meter against probe work. A `Lazy` first touch walks the whole retained store
    // and consumes a handful of steps: the **step budget does not meter probes**, so
    // `BudgetExhausted` cannot fire on the work that dominates a cold keyed decide. The bound
    // that does hold is the declared horizon, and the work is published (`rebuild_events`).
    let lazy = frame_caps(64, ROUTE_COPY_DEFAULT, KeyMaterialization::Lazy);
    let out_lazy = load(&parsed.policy, &lazy, horizon);
    assert!(out_lazy.accepted(), "G50: the lazy fixture was refused: {:?}", out_lazy.refusals); // panic-ok: gate assertion
    let d_lazy = drive(&out_lazy.loaded, &schema, 1_024, 8, 4_096);
    println!(
        "G50 tag=class_step_meter store_entries=1024 queries=8 decision_steps={} \
         budget=4096 budget_exhausted={} partition_rebuilds={} rebuild_events={} \
         bounded_builds={} full_builds={} route_probes={}",
        d_lazy.rep.decision_steps,
        d_lazy.rep.budget_exhausted,
        d_lazy.rep.partition_rebuilds,
        d_lazy.rep.rebuild_events,
        d_lazy.rep.bounded_builds,
        d_lazy.rep.full_builds,
        d_lazy.rep.route_probes,
    );
    assert_eq!(d_lazy.rep.budget_exhausted, 0, "G50: the step meter now meters probes — update this row"); // panic-ok: gate assertion
    assert!(
        d_lazy.rep.rebuild_events >= 1_024,
        "G50: the probe work this row is about stopped happening (rebuild_events={})",
        d_lazy.rep.rebuild_events
    ); // panic-ok: gate assertion
    assert!(
        d_lazy.rep.rebuild_events <= horizon as u64 * d_lazy.rep.partition_rebuilds.max(1),
        "G50: probe work escaped the declared horizon bound: {} events over {} rebuilds at horizon {horizon}",
        d_lazy.rep.rebuild_events,
        d_lazy.rep.partition_rebuilds,
    ); // panic-ok: gate assertion

    // Row: the span bound against a new key stream. A key with no feeders of its own cannot reach
    // `build_depth` feeders, so every build of a new key is a **full** store walk, not
    // span-bounded one; the loader knows the horizon, and publishes which kind of build ran.
    assert_eq!(d_lazy.rep.bounded_builds, 0, "G50: a new-key build reached its span bound — update this row"); // panic-ok: gate assertion
    assert!(d_lazy.rep.full_builds > 0, "G50: no full build ran, so this row proves nothing"); // panic-ok: gate assertion

    // Row: `max_field_pool_bytes`. The load publishes the declared ceiling; the store enforces
    // cap it derived from its own horizon, so the two are only equal when the caller declares
    // pool from the policy. Printed here in raw bytes so the disagreement is a number, not
    // sentence, and the runtime path is a counted refusal (`FieldPoolExceeded`), never a silent
    // saturation.
    let declared_pool = lazy.max_field_pool_bytes;
    let needed_pool = jtl0::store::field_pool_bytes_for(horizon, schema.max_declared_arity());
    let enforced_pool =
        jtl0::store::field_pool_bytes_for(horizon, jtl0::value::MAX_FIELDS_PER_KIND);
    println!(
        "G50 tag=class_field_pool declared_max_field_pool_bytes={declared_pool} B horizon={horizon} \
         widest_declared_arity={} needed_at_horizon={} B enforced_by_Store::with_reserve={} B \
         run_pool_bytes={} B run_regrowths={} run_refusals={} declared_cap_in_load_report={}",
        schema.max_declared_arity(),
        needed_pool,
        enforced_pool,
        d_lazy.rep.store_field_pool_bytes,
        d_lazy.rep.store_field_pool_regrowths,
        d_lazy.rep.store_field_pool_refusals,
        out_lazy.report.max_field_pool_bytes,
    );
    assert_ne!(
        declared_pool, enforced_pool,
        "G50: the declared pool cap and the store's own reservation agree by accident here — \
         the class row needs the disagreement visible"
    ); // panic-ok: gate assertion
    assert!(
        d_lazy.rep.store_field_pool_refusals == 0,
        "G50: the fixture started refusing appends; the row's premise changed"
    ); // panic-ok: gate assertion

    // Row: `max_route_copy_bytes`, transient half — still a load refusal, so a scan that
    // cannot fit its own tuples is never discovered mid-scan.
    let tiny = Caps { max_route_copy_bytes: 32, ..frame_caps(64, 32, KeyMaterialization::OnCommit) };
    let out_tiny = load(&parsed.policy, &tiny, horizon);
    println!(
        "G50 tag=class_route_copy_transient cap=32 refusals={} kind={:?}",
        out_tiny.refusals.len(),
        out_tiny.refusals.first().map(|r| r.kind),
    );
    assert_eq!(out_tiny.refusals.len(), 1, "G50: the transient tuple half is no longer priced at load"); // panic-ok: gate assertion
    assert_eq!(
        out_tiny.refusals[0].kind,
        jtl0::admit::RefusalKind::RouteCopyCap,
        "G50: the transient tuple refusal changed class"
    ); // panic-ok: gate assertion

    // Row: the caps that only ever refuse at load — the class is "declared == enforced" by
    // construction. Each row prints the measured value the loader used.
    let per_key = out_lazy
        .loaded
        .rules
        .first()
        .and_then(|r| r.partition.as_ref())
        .map(|pl| pl.per_key_reserve)
        .unwrap_or(0);
    println!(
        "G50 tag=class_load_only_caps per_key_reserve={per_key} B \
         key_table_reserve={} B summary_slots={} witness_queue_cap={} B intern_entries={} \
         intern_bytes={} denial_payload_cap={} B guard_program_reserve={} B event_kinds={} \
         route_index_reserve={} B",
        out_lazy.report.key_table_reserve_bytes,
        out_lazy.report.summary_slots_held,
        out_lazy.report.max_witness_queue_bytes,
        out_lazy.report.max_intern_entries,
        out_lazy.report.max_intern_bytes,
        out_lazy.report.max_denial_payload_bytes,
        out_lazy.report.guard_program_reserve_bytes,
        out_lazy.report.event_kinds,
        jtl0::partition::route_index_bytes(64),
    );
}
