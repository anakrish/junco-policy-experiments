// Copyright (c) Microsoft Corporation.
// Licensed under the MIT License.

//! Gate: the prose a refusal hands the caller is bounded, and the identity it carries survives
//! the bound.
//!
//! **The defect this owns.** A refusal renders the key it refused, and the rendering had no
//! ceiling: `render_key` formatted every coordinate whole and joined them, so an over-cap decision
//! about a hostile key embedded that key's text. Measured in the `refusal 2000 16 65536`
//! shape: **66 108 B and 19 allocations per over-cap decision** — 2 000 asks about one rule is 132
//! MB of prose. The same class at ask-routing time: the unknown-rule note joined **every** loaded
//! rule id, so `decide` on a policy of 128 rules cost **139 allocations per call** — and a rule id
//! is a free-form string, so the note's size was bounded by nothing. Both sites are on the decide
//! path, both are pure output, and no verdict or counter moves when they are fixed: the unit is
//! bytes handed to a caller, which the v1 claim says must be bounded by declared numbers.
//!
//! (The original report cited `uncert_over` and `Report::note_key_capacity` at the older revision. At this
//! HEAD the key rendering sits in `eval::render_key` and is reached from every keyed refusal —
//! key-cap, scan, cold replay, un-interned coordinate — and the join-every-id site is the
//! `RuleNotLoaded` note in `Monitor::decide`; `Report::note_key_capacity` takes numbers only. The
//! gate pins the two live shapes, not the old line numbers.)
//!
//! **What the fix promises**, and both halves can fail:
//!
//! 1. a refusal that elides says so and stays identifiable: at most
//!    `eval::REFUSAL_KEY_RENDER_BYTES` of the key, then `… N B elided of M B, key digest <16 hex>`,
//!    the digest taken over the **whole** rendering — so two keys sharing their first 96 bytes
//!    still name different keys — and the same shape for the id list
//!    (`… N of M ids elided, id-set digest <16 hex>`);
//! 2. the rendered size does not grow with the hostile input: across keys of 64 B, 16 KiB and
//!    256 KiB, and across policies of 16, 32 and 128 rules, the message and the excerpt inside it
//!    stay inside bounds **derived from the published constants**, not fitted to this output.
//!
//! A short key — every key the other gates and the published E7 rows use — renders exactly as it
//! did, with no marker and no digest. That control arm is what separates a bound from a mangling.
//!
//! Two mutation controls, each restoring exactly one half:
//!
//! * `fault-refusal-key-verbatim` — `render_key` formats every coordinate whole and joins it again.
//! * `fault-refusal-ids-whole` — the unknown-rule note joins every loaded id again.
//!
//! Run: `cargo test --release --test fault_refusal_prose_size`
//! Red demo: `cargo test --release --features fault-refusal-key-verbatim --test fault_refusal_prose_size`
//! and `cargo test --release --features fault-refusal-ids-whole --test fault_refusal_prose_size`.

use jtl0::admit::{load, Caps, Mode, Policy, Rule};
use jtl0::eval::{
    Monitor, UncertifiedWhy, Verdict, REFUSAL_ID_LIST_BYTES, REFUSAL_ID_MARKER_BOUND,
    REFUSAL_KEY_MARKER_BOUND, REFUSAL_KEY_RENDER_BYTES,
};
use jtl0::guard::{g_cmp, g_field, g_lit, CmpOp};
use jtl0::pattern;
use jtl0::report::Report;
use jtl0::store::Store;
use jtl0::value::{Event, Schema, Sort, Value};

/// The absolute ceiling this gate publishes for one rendered refusal (`{:?}` of an
/// `Uncertification`) about a hostile input. Everything in that message is a fixed template, a
/// number, or one of the two bounded excerpts, so 2 KiB leaves room for the templates to grow
/// while still being a fifth of the smallest hostile key the arms feed it.
const REFUSAL_PROSE_BYTES: usize = 2_048;

/// Key payload lengths the arms drive: 2x, 8x and 32x the per-key content ceiling, spanning a 16x
/// range of hostile key. Flatness across these three is the claim; a key inside the render budget
/// is pinned by the whole-rendering control arm instead, because a key that small is not refused
/// by the content ceiling at all.
const KEY_SIZES: [usize; 3] = [16 * 1024, 64 * 1024, 256 * 1024];

/// Wide enough to admit those keys as store values (`Caps::max_value_bytes` is the per-value
/// content ceiling from the value-content gate; these arms are about the *refusal*, so the values
/// have to be legal inputs).
const VALUE_CEILING: usize = 512 * 1024;

fn schema() -> Schema {
    let mut s = Schema::new();
    s.add_kind("ev", &[("who", Sort::Entity), ("flag", Sort::Int)])
        .expect("panic-ok: fixture kinds are legal");
    s
}

fn key_text(len: usize) -> String {
    let mut k = String::from("hostile-");
    k.push_str(&"y".repeat(len.saturating_sub(8)));
    k
}

fn ev(who: &str, flag: i64) -> Event {
    Event::new(0, vec![Value::Entity(who.to_string()), Value::Int(flag)])
}

/// `rules` keyed `past(1, window)` rules partitioned on `who`. The count posture (no `within(T)`)
/// keeps these arms about which key is answerable, not about a clock.
fn keyed_policy(rules: usize, window: usize) -> Policy {
    let mut p = Policy::new(schema());
    for i in 0..rules {
        let hot = p.add_guard(
            &format!("hot{i}"),
            g_cmp(g_field("flag"), CmpOp::Eq, g_lit(Value::Int(1))),
        );
        p.add_rule(
            Rule::new(&format!("wide_hot{i}"), Mode::Forbid, pattern::past(1, window, hot))
                .on_kind(0)
                .partitioned(&["who"], &[]),
        );
    }
    p
}

/// The posture: **both per-key answer tiers disarmed** (G54 / G55 own those tiers), so a key the
/// key table will not take reaches the refusal that renders the key. `key_bytes` chooses *which*
/// key ceiling binds: the per-key content ceiling, or the count cap with a roomy content ceiling.
fn caps(rules: usize, window: usize, key_cap: usize, key_bytes: usize) -> Caps {
    Caps {
        max_window: window,
        max_rules: rules,
        max_keys_per_rule: key_cap,
        max_key_bytes: key_bytes,
        max_value_bytes: VALUE_CEILING,
        max_key_state_bytes_per_rule: 0,
        max_fallback_scan_bytes_per_rule: 0,
        max_state_bytes_per_rule: 1 << 20,
        max_state_bytes_total: 1 << 22,
        ..Caps::default()
    }
}

/// Load the fixture and feed it `fed`, in the posture named by `c`.
fn drive(c: &Caps, fed: &[String]) -> (jtl0::admit::LoadedPolicy, Monitor, Store, Report) {
    let p = keyed_policy(c.max_rules, 8);
    let out = load(&p, c, 64);
    assert!(out.accepted(), "the fixture policy must load: {:?}", out.refusals);
    let l = out.loaded;
    let mut mon = Monitor::new(&l);
    // The store's own per-value content ceiling (`Caps::max_value_bytes` has a store-side twin,
    // `Store::with_value_ceiling`); these arms need the hostile key to be a LEGAL event, so the
    // ceiling is raised and the refusal is produced by the key ceilings, not by the append.
    let mut st = Store::new(64).with_value_ceiling(VALUE_CEILING);
    let sch = schema();
    for w in fed {
        st.append(&sch, &ev(w, 1)).expect("panic-ok: fixture append");
    }
    let mut rep = Report::new();
    mon.commit(&l, &st, &mut rep);
    (l, mon, st, rep)
}

/// The rendered refusal for a key of `key_len` payload bytes that the **per-key content ceiling**
/// will not take (the oversized-key shape), with the class the refusal was filed under.
fn refusal_content_with_why(key_len: usize) -> (String, UncertifiedWhy) {
    let key = key_text(key_len);
    let c = caps(1, 8, 4, 8_192);
    let (l, mut mon, st, mut rep) = drive(&c, &[key.clone()]);
    let asked = l.rules[0].id.clone();
    let v = mon.decide(&l, &st, &asked, &ev(&key, 1), 1 << 20, &mut rep);
    match v {
        Verdict::Uncertified(ref u) => {
            assert_eq!(u.rule_id, asked, "the refusal names the rule it is about");
            (format!("{u:?}"), u.why)
        }
        other => panic!("expected an uncertified refusal about an unbindable key, got {other:?}"),
    }
}

fn refusal_content(key_len: usize) -> String {
    refusal_content_with_why(key_len).0
}

/// The rendered refusal for a key the **count cap** will not take: one anchor key is bound first,
/// then the hostile key is asked about at a table that is already at its cap. This is the refusal
/// the old `uncert_over` site produced ("key (…) is not resident and the key table is at its
/// cap"), with the key rendered twice in the old code and once here.
fn refusal_count_cap(key_len: usize) -> String {
    let key = key_text(key_len);
    let c = caps(1, 8, 1, 1 << 20);
    let (l, mut mon, st, mut rep) = drive(&c, &[key.clone(), String::from("anchor")]);
    let asked = l.rules[0].id.clone();
    // Bind the anchor key first: with the Lazy posture the decide is what binds.
    let a = mon.decide(&l, &st, &asked, &ev("anchor", 1), 1 << 20, &mut rep);
    assert!(!a.is_uncertified(), "the anchor key must bind at cap 1: {a}");
    let v = mon.decide(&l, &st, &asked, &ev(&key, 1), 1 << 20, &mut rep);
    uncert_of(v, &asked)
}

fn uncert_of(v: Verdict, asked_rule: &str) -> String {
    match v {
        Verdict::Uncertified(u) => {
            assert_eq!(u.rule_id, asked_rule, "the refusal names the rule it is about");
            format!("{u:?}")
        }
        other => panic!("expected an uncertified refusal about an unbindable key, got {other:?}"),
    }
}

/// A refusal whose key is small enough to print whole: the count cap refuses it (the table is
/// already full), so the template is the same and the key is not elided.
fn refusal_count_cap_short() -> String {
    let c = caps(1, 8, 1, 1 << 20);
    let (l, mut mon, st, mut rep) = drive(&c, &[String::from("anchor"), String::from("zz")]);
    let asked = l.rules[0].id.clone();
    let a = mon.decide(&l, &st, &asked, &ev("anchor", 1), 1 << 20, &mut rep);
    assert!(!a.is_uncertified(), "the anchor key must bind at cap 1: {a}");
    let v = mon.decide(&l, &st, &asked, &ev("zz", 1), 1 << 20, &mut rep);
    uncert_of(v, &asked)
}

// ------------------------------------------------------- the key inside a refusal ----

/// The adversarial shape: an over-cap decision embeds the oversized key text. After the fix the key
/// excerpt inside the message is bounded by the published allowance, the message stays under the
/// published ceiling for both keyed refusal templates, the size is flat across a 16x range of
/// hostile key, and the elision is explicit.
#[test]
fn an_over_cap_refusal_bounds_a_long_key_by_prefix_count_and_digest() {
    let runs = [
        (
            "key-content ceiling",
            KEY_SIZES.iter().map(|l| (*l, refusal_content(*l))).collect::<Vec<_>>(),
        ),
        (
            "key-table / count cap",
            KEY_SIZES.iter().map(|l| (*l, refusal_count_cap(*l))).collect::<Vec<_>>(),
        ),
    ];
    for (label, rows) in runs {
        for (len, r) in &rows {
            // 1. the unit the fix is about: the rendered key excerpt, bounded by the published
            //    constants (kept prefix + elision marker), not by a number fitted to this output.
            let excerpt = key_excerpt(r);
            assert!(
                excerpt.len() <= REFUSAL_KEY_RENDER_BYTES + REFUSAL_KEY_MARKER_BOUND,
                "{label}: the refusal prints {} B of a {len} B key, over {} + {} B: {excerpt}",
                excerpt.len(),
                REFUSAL_KEY_RENDER_BYTES,
                REFUSAL_KEY_MARKER_BOUND
            );
            assert!(
                r.len() <= REFUSAL_PROSE_BYTES,
                "{label}: the whole refusal about a {len} B key renders {} B, over the published \
                 {REFUSAL_PROSE_BYTES} B ceiling",
                r.len()
            );
            // 2. identity survives the bound: the rule id, the kept head of the key, the elision
            //    arithmetic, and a digest of the whole rendering.
            assert!(r.contains("wide_hot0"), "{label}: the rule id must stay in the message: {r}");
            assert!(r.contains("hostile-yyy"), "{label}: the kept prefix must be the key's own head: {r}");
            let (elided, full) = elided_counts(r);
            assert_eq!(
                full,
                len + 1,
                "{label}: the stated full length must be the key's own rendered length ({len} plus \
                 its `@`): {elided}/{full}"
            );
            assert!(
                full - elided <= REFUSAL_KEY_RENDER_BYTES,
                "{label}: at most {REFUSAL_KEY_RENDER_BYTES} B of the key may be printed, kept {}",
                full - elided
            );
            assert_eq!(digest_in(r).len(), 16, "{label}: the digest must be 16 hex digits: {r}");
            println!(
                "prose-size {label}: key {len} B -> message {} B, key excerpt {} B, elided {elided} B \
                 of {full} B, digest {}",
                r.len(),
                excerpt.len(),
                digest_in(r)
            );
        }
        // 3. flatness across a 16x range of hostile key: the message may move only by the published
        //    allowance for the kept prefix plus the marker.
        let lo = rows.iter().map(|(_, b)| b.len()).min().unwrap();
        let hi = rows.iter().map(|(_, b)| b.len()).max().unwrap();
        assert!(
            hi - lo <= REFUSAL_KEY_RENDER_BYTES + REFUSAL_KEY_MARKER_BOUND,
            "{label}: the refusal grew with the hostile key: {} B -> {} B over {:?}",
            lo,
            hi,
            rows.iter().map(|(l, b)| (*l, b.len())).collect::<Vec<_>>()
        );
    }
}

/// The same key the **count** cap refuses, in the template that used to render it twice: the old code
/// embedded the key in both the note and the measured line. The measured line is numbers now, and
/// the note prints the key once, bounded.
#[test]
fn the_at_its_cap_refusal_prints_the_key_once_and_bounded() {
    let len = 64 * 1024;
    let r = refusal_count_cap(len);
    assert_eq!(
        r.matches("key digest").count(),
        1,
        "the key is named once, not once per field of the refusal: {r}"
    );
    assert!(
        r.matches(&key_text(len)).count() == 0,
        "the key's text must not appear whole anywhere in the refusal"
    );
    let (elided, full) = elided_counts(&r);
    assert_eq!(full, len + 1, "the refusal states the key's full rendered length: {elided}/{full}");
    assert_eq!(
        r.matches("MAX_KEYS_PER_RULE = 1").count(),
        1,
        "the count cap is still named exactly once: {r}"
    );
}

/// Two hostile keys that share their first `REFUSAL_KEY_RENDER_BYTES` of text must not collapse
/// into one message: the digest covers the whole rendering, so the refusal still names one key
/// rather than "some key with this prefix".
#[test]
fn two_long_keys_that_share_a_prefix_stay_distinguishable() {
    let len = 64 * 1024;
    let mut a = key_text(len);
    a.truncate(len - 1);
    a.push('A');
    let mut b = key_text(len);
    b.truncate(len - 1);
    b.push('B');
    assert_eq!(
        a[..REFUSAL_KEY_RENDER_BYTES],
        b[..REFUSAL_KEY_RENDER_BYTES],
        "the fixture is only interesting if the two keys share their rendered prefix"
    );
    let ra = refusal_content_key(&a);
    let rb = refusal_content_key(&b);
    let da = digest_in(&ra);
    let db = digest_in(&rb);
    assert!(!da.is_empty() && !db.is_empty(), "both refusals must carry a digest: {ra}");
    assert_ne!(da, db, "two different keys must not print the same digest: {da} vs {db}");
    assert_eq!(da, digest_in(&refusal_content_key(&a)), "the digest must be stable, not run-dependent");
    let ca = elided_counts(&ra);
    let cb = elided_counts(&rb);
    assert_eq!(ca, cb, "same length, same elision arithmetic: {ra} / {rb}");
    assert!(ca.1 > len, "the stated full length is the key's own: {ca:?}");
}

/// One hostile key asked twice keeps the same refusal class, and the same drive still answers a
/// boundable key definitely: the bound is disclosure, not a verdict change.
#[test]
fn a_short_key_still_renders_whole_and_a_refusal_class_does_not_move() {
    let r = refusal_count_cap_short();
    assert!(r.contains("key (@zz"), "a short key must be printed whole: {r}");
    assert!(!r.contains("elided"), "no elision marker for a short key: {r}");
    assert!(!r.contains("digest"), "no digest for a short key: {r}");

    let c = caps(1, 8, 4, VALUE_CEILING);
    let (l, mut mon, st, mut rep) = drive(&c, &[key_text(64 * 1024), String::from("k1")]);
    let asked = l.rules[0].id.clone();
    let resident = mon.decide(&l, &st, &asked, &ev("k1", 1), 1 << 20, &mut rep);
    assert!(resident.is_deny(), "a bindable key is still answered definitely: {resident:?}");
    let (hostile, why) = refusal_content_with_why(64 * 1024);
    assert_eq!(
        why,
        UncertifiedWhy::KeyCapExceeded,
        "the bound must not change the refusal class the count/content caps have always given"
    );
    assert!(
        hostile.contains("MAX_KEY_BYTES = 8192 B"),
        "the content ceiling is still the number the refusal names: {hostile}"
    );
}

// ------------------------------------------------------ the id list in a refusal ----

/// The other half of the finding: asking for a rule id the policy does not load used to name every
/// loaded id — 139 allocations per ask at 128 rules, bounded by nothing. The note still has to be
/// actionable, so it keeps the id that was asked for, some loaded ids, the count, and a digest of
/// the whole set.
#[test]
fn the_unknown_rule_note_does_not_grow_with_the_policy() {
    let mut rows = Vec::new();
    for rules in [16usize, 32, 64, 128] {
        let c = caps(rules, 8, 4, 8_192);
        let (l, mut mon, st, mut rep) = drive(&c, &[String::from("a")]);
        let v = mon.decide(&l, &st, "the_id_that_was_never_loaded", &ev("a", 1), 1 << 20, &mut rep);
        let u = match v {
            Verdict::Uncertified(u) => u,
            other => panic!("expected an uncertification for an unloaded rule id, got {other:?}"),
        };
        assert_eq!(u.why, UncertifiedWhy::RuleNotLoaded);
        assert_eq!(rep.rule_not_loaded, 1, "the refusal is counted once");
        let msg = format!("{u:?}");
        let excerpt = id_excerpt(&msg);
        println!(
            "prose-size unknown-rule note: {rules} rules -> message {} B, id excerpt {} B \
             ({} ids shown, digest {})",
            msg.len(),
            excerpt.len(),
            excerpt.matches(',').count() + 1,
            digest_in(&msg)
        );
        assert!(
            msg.contains("the_id_that_was_never_loaded"),
            "the note must name the id that was asked for: {msg}"
        );
        assert!(
            msg.contains("wide_hot0"),
            "the note must still show loaded ids, or it cannot point at a good one: {msg}"
        );
        if rules > REFUSAL_ID_LIST_MAX_ARM {
            assert!(
                msg.contains(&format!("{rules} ids elided")) && msg.contains("id-set digest "),
                "with {rules} loaded rules the note must say how many it left out and identify the set: {msg}"
            );
        }
        let excerpt = id_excerpt(&msg);

        assert!(
            excerpt.len() <= REFUSAL_ID_LIST_BYTES + REFUSAL_ID_MARKER_BOUND,
            "the id list itself is {} B at {rules} rules, over {} + {} B",
            excerpt.len(),
            REFUSAL_ID_LIST_BYTES,
            REFUSAL_ID_MARKER_BOUND
        );
        assert!(msg.len() <= REFUSAL_PROSE_BYTES, "{rules} rules -> {} B of note", msg.len());
        rows.push((rules, msg.len(), excerpt.len()));
    }
    // Flat once the list cap is engaged: the only thing allowed to grow is the rule count inside
    // "N of M ids elided". Compare the two largest policies.
    let (_, m32, e32) = rows[1];
    let (_, m128, e128) = rows[3];
    assert!(
        m128.abs_diff(m32) <= 2 * "18446744073709551615".len(),
        "the note grew from {m32} B at 32 rules to {m128} B at 128 rules: {rows:?}"
    );
    assert!(
        e32.abs_diff(e128) <= 2 * "18446744073709551615".len(),
        "the id excerpt grew with the policy: {rows:?}"
    );
}

const REFUSAL_ID_LIST_MAX_ARM: usize = 16;

/// The digest has to identify the **whole** loaded set, not the part that was printed: two policies
/// with the same first 16 ids and a different last id must not print the same reference.
#[test]
fn the_id_digest_identifies_the_whole_loaded_set() {
    let note = |rule_ids: &[&str]| {
        let mut p = Policy::new(schema());
        for (i, id) in rule_ids.iter().enumerate() {
            let hot = p.add_guard(
                &format!("g{i}"),
                g_cmp(g_field("flag"), CmpOp::Eq, g_lit(Value::Int(1))),
            );
            p.add_rule(Rule::new(*id, Mode::Forbid, pattern::past(1, 8, hot)).on_kind(0));
        }
        let out = load(&p, &Caps { max_rules: rule_ids.len() as usize, ..Caps::default() }, 64);
        assert!(out.accepted(), "{:?}", out.refusals);
        let l = out.loaded;
        let mut mon = Monitor::new(&l);
        let st = Store::new(8);
        let mut rep = Report::new();
        let v = mon.decide(&l, &st, "nope", &ev("a", 1), 1 << 20, &mut rep);
        format!("{v:?}")
    };
    // ** why these ids are distinct.** This fixture used to draw its 20 head ids from four
    // names, which is a policy where two rules share an id — and `load` now refuses that
    // (`RefusalKind::DuplicateRuleId`, because ask routing is by id and a shadowed `forbid` is a
    // hidden false allow). The repair makes the arm say more, not less: the digest now identifies a
    // set of 21 ids rather than 5, the printed prefix is still identical between the two policies,
    // and the two assertions are unchanged in kind (the digests differ, and are stable per set).
    let head: Vec<String> = (0..20).map(|i| format!("a{i}")).collect();
    let mut x = head.clone();
    x.push("tail_alpha".to_string());
    let mut y = head.clone();
    y.push("tail_bravo".to_string());
    fn as_refs(v: &[String]) -> Vec<&str> {
        v.iter().map(String::as_str).collect()
    }
    let nx = note(&as_refs(&x));
    let ny = note(&as_refs(&y));
    let dx = digest_in(&nx);
    let dy = digest_in(&ny);
    assert!(!dx.is_empty() && !dy.is_empty(), "both notes must carry a digest: {nx}");
    assert_ne!(dx, dy, "the printed prefix is identical, so only the digest tells these apart");
    assert_eq!(dx, digest_in(&note(&as_refs(&x))), "the digest is a property of the set, not of the run");
}

// ------------------------------------------------------------- message plumbing ----

/// The refusal about one specific hostile key, content ceiling at the shipped default.
fn refusal_content_key(key: &str) -> String {
    let c = caps(1, 8, 4, 8_192);
    let (l, mut mon, st, mut rep) = drive(&c, &[key.to_string()]);
    let asked = l.rules[0].id.clone();
    let v = mon.decide(&l, &st, &asked, &ev(key, 1), 1 << 20, &mut rep);
    uncert_of(v, &asked)
}

/// Pull the `key digest <hex>` / `id-set digest <hex>` reference out of a rendered refusal.
fn digest_in(msg: &str) -> String {
    for tag in ["key digest ", "id-set digest "] {
        if let Some(i) = msg.find(tag) {
            let rest = &msg[i + tag.len()..];
            let end = rest.find(|c: char| !c.is_ascii_hexdigit()).unwrap_or(rest.len());
            return rest[..end].to_string();
        }
    }
    String::new()
}

/// `(elided, full)` from the `… N B elided of M B` marker.
fn elided_counts(msg: &str) -> (usize, usize) {
    let i = msg
        .find(" B elided of ")
        .unwrap_or_else(|| panic!("no elision marker in {msg}"));
    let left = msg[..i].rsplit(' ').next().unwrap_or("0");
    let right = msg[i + " B elided of ".len()..]
        .split(' ')
        .next()
        .unwrap_or("0");
    (
        left.parse().unwrap_or_else(|_| panic!("bad elided count in {msg}")),
        right.parse().unwrap_or_else(|_| panic!("bad full length in {msg}")),
    )
}

/// The rendered key inside a refusal, between `key (` and the `)` that closes it.
fn key_excerpt(msg: &str) -> String {
    let i = msg
        .find("key (")
        .unwrap_or_else(|| panic!("the refusal does not render a key: {msg}"));
    let rest = &msg[i + "key (".len()..];
    let end = rest
        .find(')')
        .unwrap_or_else(|| panic!("unterminated key rendering in {msg}"));
    rest[..end].to_string()
}

/// The id list the note actually printed, between `loaded ids: ` and the `)` that closes it.
fn id_excerpt(msg: &str) -> String {
    let i = msg
        .find("loaded ids: ")
        .unwrap_or_else(|| panic!("the note does not list loaded ids: {msg}"));
    let rest = &msg[i + "loaded ids: ".len()..];
    let end = rest.find("); a rule the loader refused").unwrap_or(rest.len());
    rest[..end].to_string()
}
