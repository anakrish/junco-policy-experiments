// Copyright (c) Microsoft Corporation.
// Licensed under the MIT License.

//! **GATE G27 — the intern pool is a cache: its cap may not move a verdict.**
//!
//! The ruling in `src/value.rs` says authority is the *value*, and a `Symbol` is only
//! comparison speed-up. If that is true, then changing the pool's size — evicting nothing
//! but admitting less, i.e. pushing every candidate value onto the content-comparison slow
//! path — cannot change any answer. This gate proves it by differential instead of asserting
//! it, over the **same fixed corpora** (`gen::corpus`, plus the churn shape that
//! `churn_column` builds below), under four spellings of the same logical values
//!
//! | setting | `max_intern_entries` | what it forces |
//! |---|---|---|
//! | `indexed` | (one pool, minted up front) | the alphabet interned once, every literal interned (`gen::Texts::indexed`) |
//! | `cap1` | 1 | every value after the first takes the bypass path (`Value::UninternedText`) |
//! | `default` | 4 096 (1 MiB) | the published cap: resident until the cap, bypass after |
//! | `huge` | 1 048 576 (1 GiB) | everything resident: the earlier shape, with a cap |
//!
//! The rng stream does not depend on the setting, so case *i* is the same policy, the same
//! history and the same candidate values in all four columns — only their representation
//! differs. **A divergence is a correctness bug**: it would mean the cache is deciding
//! answers, and the change stops until it is resolved. 0 divergences is asserted below,
//! over 400 corpus cases × 2 paths (cold and warm) × 3 churn settings, plus 2 000 churned
//! unique candidate values × 3 settings.
//!
//! The *cost* of the slow path is a separate question from its correctness, and it is priced
//! where machine-dependent numbers belong: `examples/intern_growth_churn.rs` + `tools/intern-growth-churn-run.sh`
//! (ns / decision and allocs / decision per setting). What this gate keeps deterministic is
//! verdicts and the counters.

use jtl0::admit::{load, Caps, Mode, Policy, Rule};
use jtl0::eval::{decide, Monitor, Verdict};
use jtl0::guard::{g_cmp, g_field, g_lit, CmpOp};
use jtl0::gen;
use jtl0::pattern;
use jtl0::report::Report;
use jtl0::store::Store;
use jtl0::value::{Event, Schema, Sort, Symbol, TextIntern, Value};

const SEED: u64 = 0x2026_1125_5EED; // the G1 / G10 / G20 corpus seed
const CASES: usize = 400;

/// The four settings of the differential (see the module doc).
fn settings() -> Vec<(&'static str, Option<Caps>)> {
    vec![
        ("indexed", None),
        (
            "cap1",
            Some(Caps { max_intern_entries: 1, max_intern_bytes: 1 << 20, ..Caps::default() }),
        ),
        ("default", Some(Caps::default())),
        (
            "huge",
            Some(Caps {
                max_intern_entries: 1_048_576,
                max_intern_bytes: 1 << 30,
                ..Caps::default()
            }),
        ),
    ]
}

/// A verdict, spelled so that "not the same answer" is visible in one string.
fn key(v: &Verdict) -> String {
    match v {
        Verdict::Allow => "allow".to_string(),
        Verdict::Deny(_) => "deny".to_string(),
        Verdict::Uncertified(u) => format!("uncertified:{:?}", u.why),
    }
}

/// One column of the differential: run the fixed G1 corpus with text values spelled through
/// `pool` (or through no pool at all), cold path and warm path, and return one verdict key
/// per case per path, plus the pool's counters.
fn corpus_column(name: &str, pool: &Option<Caps>) -> (Vec<String>, Report) {
    let mut rep = Report::new();
    let mut verdicts = Vec::new();
    let mut cases = Vec::new();
    let mut intern = match pool {
        Some(c) => Some(TextIntern::with_caps(c)),
        None => None,
    };
    match (&mut intern, pool) {
        (Some(intern), Some(caps)) => {
            let (c, tx) = gen::corpus_pooled(SEED, CASES, caps);
            cases = c;
            intern.publish(&mut rep);
            let _ = tx;
        }
        (None, None) => {
            cases = gen::corpus(SEED, CASES);
        }
        _ => unreachable!(), // panic-ok: gate fixture, the two arms above are the whole table
    }
    for case in &cases {
        let caps = pool.clone().unwrap_or_default();
        let out = load(&case.policy, &caps, gen::HORIZON);
        assert!(out.accepted(), "G27 needs every corpus policy loaded: {}", case.label);
        let loaded = out.loaded;
        let rule = &case.policy.rules[case.rule_idx];
        let compiled = loaded.rule(&rule.id).expect("rule id survives load"); // panic-ok: corpus invariant, pinned by G1

        // cold path
        let mut rep_c = Report::new();
        let vc = decide(compiled, &loaded, &case.history, &case.candidate, 5000, &mut rep_c);
        rep.merge(&rep_c);

        // warm path
        let mut mon = Monitor::new(&loaded);
        let mut rep_w = Report::new();
        mon.commit(&loaded, &case.history, &mut rep_w);
        let vw = mon.decide(&loaded, &case.history, &rule.id, &case.candidate, 64, &mut rep_w);
        rep.merge(&rep_w);

        assert_eq!(key(&vc), key(&vw), "G1's warm==cold claim broke in setting {name}: {}", case.label);
        verdicts.push(key(&vc));
        verdicts.push(key(&vw));
    }
    (verdicts, rep)
}

/// The churn shape: one `lock` rule, empty store, unique
/// 256-byte candidate values interned per decision. Same rule, same values, four spellings.
fn churn_column(name: &str, pool: &Caps, n: usize) -> (Vec<String>, Report, TextIntern) {
    let mut intern = TextIntern::with_caps(pool);
    let mut schema = Schema::new();
    schema
        .add_kind("lock", &[("p", Sort::Text), ("a", Sort::Text), ("r", Sort::Text)])
        .expect("kind"); // panic-ok: fixture schema
    let mut p = Policy::new(schema);
    let v0 = intern.intern("v0").expect("one literal fits any cap >= 1"); // panic-ok: fixture, one literal
    let g = p.add_guard("g0", g_cmp(g_field("r"), CmpOp::Eq, g_lit(Value::Text(v0))));
    p.add_rule(
        Rule::new("r0", Mode::Forbid, pattern::seq(pattern::test(g), pattern::test(g))).on_kind(0),
    );
    let out = load(&p, pool, 4096);
    assert!(out.accepted(), "churn policy must load in every setting ({name}): {:?}", out.refusals);
    let loaded = out.loaded;
    let store = Store::new(4096);
    let mut mon = Monitor::new(&loaded);
    let mut rep = Report::new();
    let mut verdicts = Vec::new();
    for i in 0..n {
        let text = big_id(i);
        let v = intern.candidate(&text);
        // The middle field is read by no guard and no key in these arms, so it reuses the churned
        // value: a hand-built `Symbol(0)` was a guessed identity.
        let e = Event::new(0, vec![v.clone(), v.clone(), v]);
        verdicts.push(key(&mon.decide(&loaded, &store, "r0", &e, 100_000, &mut rep)));
    }
    intern.publish(&mut rep);
    (verdicts, rep, intern)
}

fn big_id(i: usize) -> String {
    let head = format!("{i}|");
    let mut s = head.clone();
    s.extend((0..256 - head.len()).map(|_| '0'));
    s
}

/// The differential. Divergences must be exactly 0, in both corpora, against every other
/// setting — and the settings must genuinely differ (the bypass path must actually run), or
/// the differential would be vacuous.
#[test]
fn g27_three_cap_settings_and_the_indexed_spelling_agree_on_every_verdict() {
    let mut columns: Vec<(&str, Vec<String>, Report)> = Vec::new();
    for (name, pool) in settings() {
        let (v, rep) = corpus_column(name, &pool);
        columns.push((name, v, rep));
    }

    // Same corpus, same case order: every column must equal the first, element by element.
    let base = &columns[0];
    let mut divergences = 0usize;
    for (name, verdicts, _) in columns.iter().skip(1) {
        assert_eq!(
            verdicts.len(),
            base.1.len(),
            "setting {name} decided a different number of cases than {}",
            base.0
        );
        for (i, (a, b)) in base.1.iter().zip(verdicts.iter()).enumerate() {
            if a != b {
                divergences += 1;
                if divergences <= 5 {
                    println!("G27 DIVERGENCE case {i}: {} = {a} but {name} = {b}", base.0);
                }
            }
        }
    }
    for (name, _, rep) in columns.iter() {
        println!(
            "G27 corpus {name}: cases={} verdicts={} decision_steps={} cold_replay_events={} \
             refusals={}",
            CASES * 2,
            name,
            rep.decision_steps,
            rep.cold_replay_events,
            rep.refusals,
        );
    }
    assert_eq!(divergences, 0, "the intern pool changed an answer: {divergences} divergences");

    // The verdict mix must not be degenerate, or "identical" would be free.
    let denies = base.1.iter().filter(|v| *v == "deny").count();
    let allows = base.1.iter().filter(|v| *v == "allow").count();
    println!("G27 corpus mix: deny={denies} allow={allows} cases={}", CASES * 2);
    assert!(denies > 0 && allows > 0, "a one-sided corpus proves nothing: deny={denies} allow={allows}");
}

/// The churn differential: unique candidate values per decision,
/// where the bypass path is the *normal* path. Also asserts the settings genuinely differed
/// `cap1` bypasses almost everything, `huge` bypasses nothing.
#[test]
fn g27_candidate_churn_agrees_across_cap_settings_and_the_slow_path_actually_ran() {
    let n = 2_000usize;
    let mut cols: Vec<(&str, Vec<String>, usize, u64)> = Vec::new();
    for (name, pool) in settings() {
        let pool = pool.clone().unwrap_or_default();
        let (v, rep, intern) = churn_column(name, &pool, n);
        println!(
            "G27 churn {name}: entries={} bytes={} bypasses={} evictions={} closed={} denies={}",
            rep.intern_entries,
            rep.intern_bytes,
            rep.intern_bypasses,
            rep.intern_evictions,
            intern.is_closed(),
            v.iter().filter(|k| *k == "deny").count(),
        );
        cols.push((name, v, rep.intern_entries as usize, rep.intern_bypasses));
    }
    let base = &cols[0];
    let mut divergences = 0usize;
    for (name, v, _, _) in cols.iter().skip(1) {
        for (i, (a, b)) in base.1.iter().zip(v.iter()).enumerate() {
            if a != b {
                divergences += 1;
                if divergences <= 5 {
                    println!("G27 CHURN DIVERGENCE decision {i}: {} = {a} but {name} = {b}", base.0);
                }
            }
        }
    }
    assert_eq!(divergences, 0, "the intern cap changed a churn verdict: {divergences} divergences");

    // Non-vacuity: the columns must differ in representation, not just in name.
    let cap1 = cols.iter().find(|c| c.0 == "cap1").expect("cap1 column"); // panic-ok: fixture table
    let huge = cols.iter().find(|c| c.0 == "huge").expect("huge column"); // panic-ok: fixture table
    let default = cols.iter().find(|c| c.0 == "default").expect("default column"); // panic-ok: fixture table
    assert!(cap1.3 >= (n - 2) as u64, "cap1 bypassed {} of {n}: the slow path did not run", cap1.3);
    assert!(cap1.2 <= 2, "cap1 kept {} entries in the pool: the cap did not bind", cap1.2);
    assert_eq!(huge.3, 0, "huge bypassed {}: the pool is not the resident spelling", huge.3);
    assert!(
        default.2 <= Caps::default().max_intern_entries && default.3 > 0,
        "default must sit at its published cap (entries {}, bypasses {})",
        default.2,
        default.3,
    );
}

/// The refusal columns of the ruling must also be cap-invariant where they are not bypass
/// paths: a partitioned rule refuses an un-interned key coordinate with the same reason
/// class at every cap that forces the bypass, and answers normally when the value is
/// resident. Priced as a refusal, counted, and never a silent re-decide.
#[test]
fn g27_a_partitioned_key_refusal_is_the_same_at_every_cap_that_forces_a_bypass() {
    for entries in [1usize, 8, 4096] {
        let caps = Caps { max_keys_per_rule: 4, max_intern_entries: entries, ..Caps::default() };
        let mut intern = TextIntern::with_caps(&caps);
        let mut schema = Schema::new();
        schema
            .add_kind("ev", &[("who", Sort::Text), ("n", Sort::Int)])
            .expect("kind"); // panic-ok: fixture schema
        let mut p = Policy::new(schema.clone());
        let hot = p.add_guard("hot", g_cmp(g_field("n"), CmpOp::Eq, g_lit(Value::Int(1))));
        p.add_rule(
            Rule::new("kh", Mode::Forbid, pattern::past(1, 4, hot))
                .on_kind(0)
                .partitioned(&["who"], &[]),
        );
        let out = load(&p, &caps, 64);
        assert!(out.accepted(), "{:?}", out.refusals); // panic-ok: fixture policy
        let loaded = out.loaded;
        let mut store = Store::new(64);
        // The store's key value comes out of the same pool the candidates use. `Symbol(1)` was a
        // stand-in for an identity no table minted, which is the alias the text-identity fix closed.
        let who_store = intern.candidate("who-store");
        assert!(matches!(who_store, Value::Text(_)), "the store's key value must be interned: {who_store:?}");
        for n in [1, 0] {
            store
                .append(&schema, &Event::new(0, vec![who_store.clone(), Value::Int(n)]))
                .expect("append"); // panic-ok: fixture event
        }
        let mut mon = Monitor::new(&loaded);
        let mut rep = Report::new();
        mon.commit(&loaded, &store, &mut rep);

        // A candidate whose key coordinate the pool refused: refused, with the named class,
        // at every cap that makes the value un-interned.
        // Four names, four key slots: a key-cap refusal must not be able to masquerade as
        // an intern refusal (one reason class per cause, gate G18).
        let mut refuses = 0usize;
        let mut answered = 0usize;
        for i in 0..4 {
            let v = intern.candidate(&format!("who-{i}"));
            if matches!(v, Value::Text(_)) {
                answered += 1;
                let e = Event::new(0, vec![v, Value::Int(1)]);
                let verdict = mon.decide(&loaded, &store, "kh", &e, 4096, &mut rep);
                assert!(!verdict.is_uncertified(), "a resident key coordinate must be answered: {verdict}");
            } else {
                refuses += 1;
                let e = Event::new(0, vec![v, Value::Int(1)]);
                let verdict = mon.decide(&loaded, &store, "kh", &e, 4096, &mut rep);
                match &verdict {
                    Verdict::Uncertified(u) => assert_eq!(
                        u.why,
                        jtl0::eval::UncertifiedWhy::ValueNotInterned,
                        "entries={entries}: the refusal must name the intern cause: {u:?}"
                    ),
                    other => panic!("entries={entries}: an un-interned key coordinate answered {other}"),
                }
            }
        }
        println!(
            "G27 keyed entries={entries}: answered={answered} refused={refuses} \
             uncertified_value_not_interned={} intern_bypasses={} pool_entries={}",
            rep.uncertified_value_not_interned,
            intern.bypasses(),
            intern.len(),
        );
        assert_eq!(rep.uncertified_value_not_interned, refuses as u64);
        assert_eq!(answered + refuses, 4);
    }
}
