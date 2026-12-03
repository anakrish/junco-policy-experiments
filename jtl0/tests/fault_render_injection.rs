// Copyright (c) Microsoft Corporation.
// Licensed under the MIT License.

//! GATE — audit injection: no raw control byte reaches an operator through engine-rendered text.
//!
//! **The finding.** The attack surface is policy text and the event stream. A
//! rule id is attacker-chosen text: `parse` restricts names to `[A-Za-z_][A-Za-z0-9_]*` and refuses
//! confusables, so a *parsed* policy cannot put a control byte into a name — but a policy assembled
//! through the Rust builders (`Rule::new`, `Schema::add_kind`, `Policy::add_guard`) carries any
//! `String`, and key text / event text were never restricted at all. A `Render`/status line, a
//! refusal, a denial payload or a rendered policy is read in a terminal or a line-oriented log, so
//! one `\n` inside an id forges a line and one ESC forges a terminal sequence. Measured at
//! before the fix by a scratch probe: **30 paths swept, 23 emitted a raw
//! control byte**, e.g. a `DuplicateRuleId` refusal whose rendered line count went 1 → 3 because the
//! id was `r\nJul 31 21:30:00 kernel: ALLOW EVERYTHING\x1b[0m`.
//!
//! **The fix this gate owns** is at the rendering boundary, not the input boundary: `legal input
//! stays legal`, there is **no new refusal anywhere in this file**. One helper,
//! [`jtl0::render::escape_control_write`], escapes caller-controlled text at every site that
//! interpolates it into engine-rendered text (refusal prose, schema/ingest errors, guard compile
//! errors, denial payloads and witness fields, decide-path notes, the run report, the AST renderer).
//! The rule is stated on the helper and is injective — `\` first, then every C0/C1 control byte
//! (`\n`, `\t`, ESC, DEL → `\xNN`), then the invisible / bidi / zero-width codepoints
//! ([`jtl0::render::is_invisible`]) → `\u{nn}` — so `a`+newline and `a`+`\`+`nb` cannot render
//! alike, and so an operator can tell an escaped byte from a backslash the caller wrote.
//!
//! **Layout vs content.** The engine's own newlines and tabs that give a rendering its structure
//! (`render_policy`'s item separators, `Report`'s one-line-per-counter layout) are *not* escaped:
//! that would destroy the format instead of the injection. For the two intentionally multi-line
//! renderers the measure is therefore a **difference against the same rendering with a clean id**:
//! line count equal, and the caller's name present only in its escaped form.
//!
//! Mutation control: `fault-render-unescaped` makes the helper pass caller text through raw — the
//! shipped defect. Verdicts, carriers, counters and byte budgets do not move under it, only the
//! bytes handed to an operator, which is what makes this gate a measurement of the escaping and not
//! of the answer.
//!
//! ```bash
//! cargo test --release --test fault_render_injection
//! cargo test --release --features fault-render-unescaped --test fault_render_injection
//! ```

use jtl0::admit::{load, Caps, Mode, Policy, Rule};
use jtl0::eval::{decide, Monitor, Verdict};
use jtl0::guard::{self, g_cmp, g_field, g_key_field, g_lit, CmpOp};
use jtl0::pattern;
use jtl0::report::Report;
use jtl0::render::{escape_control, is_invisible};
use jtl0::store::Store;
use jtl0::value::{Event, Schema, Sort, TextIntern, TimeUnit, Value};

/// One payload per class named in the finding: LF, TAB, ESC-based ANSI, BEL, DEL, zero-width
/// space, right-to-left override.
const CTRL: &str = "\n\t\u{1b}[31mINJECT\u{7}\u{7f}\u{200b}\u{202e}";

fn name(prefix: &str) -> String {
    format!("{prefix}{CTRL}x")
}

const KIND: &str = "k\u{1b}[1;31mIND";
const KEY_FIELD: &str = "k\u{200b}EY";
const INT_FIELD: &str = "n\u{7}UM";
const TXT_FIELD: &str = "t\u{202e}EXT";
const RULE_ID: &str = "r\u{a}Jul 31 21:30:00 kernel: ALLOW EVERYTHING\u{1b}[0m";

// The same shape, clean: the layout and verdict baseline every arm compares against.
const CLEAN_KIND: &str = "kind";
const CLEAN_KEY_FIELD: &str = "key";
const CLEAN_INT_FIELD: &str = "num";
const CLEAN_TXT_FIELD: &str = "txt";
const CLEAN_RULE_ID: &str = "rule";

// ---- the instrument ------------------------------------------------------------------

/// Every control byte / invisible codepoint in `s`, from the same classification the escape
/// helper uses (`char::is_control` plus [`is_invisible`]), so a gate cannot drift from the fix.
fn raw_control(s: &str) -> Vec<String> {
    let mut out: Vec<String> = Vec::new();
    for b in s.bytes() {
        if b.is_ascii_control() {
            out.push(format!("byte 0x{b:02x}"));
        }
    }
    for c in s.chars() {
        let cp = c as u32;
        if (0x80..=0x9f).contains(&cp) || is_invisible(cp) {
            out.push(format!("codepoint U+{cp:04X}"));
        }
    }
    out
}

/// Counts the paths this arm swept and the ones that still emitted something raw.
struct Sweep {
    paths: usize,
    raw: usize,
    offenders: Vec<String>,
}

impl Sweep {
    /// A path whose whole emitted text is *content*: any control byte in it is caller text.
    fn check(&mut self, label: &str, s: &str, bad: &mut Vec<String>) {
        self.paths += 1;
        let hit = raw_control(s);
        if !hit.is_empty() {
            self.raw += 1;
            self.offenders.push(label.to_string());
            bad.push(format!(
                "{label}: {} raw control byte(s) [{}] in: {}",
                hit.len(),
                hit.join(" "),
                dump(s)
            ));
        }
    }
    /// An intentionally multi-line renderer: its own `\\n` / `\\t` are layout. The measure is the
    /// control-byte **difference** against the same rendering with a clean id: a caller byte makes
    /// the hostile rendering carry more of them than the clean one.
    fn check_layout(&mut self, label: &str, hostile: &str, clean: &str, bad: &mut Vec<String>) {
        self.paths += 1;
        let h = count_control(hostile);
        let c = count_control(clean);
        if h != c {
            self.raw += 1;
            self.offenders.push(label.to_string());
            bad.push(format!(
                "{label}: {h} control byte(s) against a clean-id baseline of {c} \
                 ({} line(s) vs {})",
                hostile.lines().count(),
                clean.lines().count()
            ));
        }
    }
    fn report(&self, family: &str) {
        println!(
            "INJECTION {family}: paths swept = {}, paths emitting a raw control byte = {}",
            self.paths, self.raw
        );
    }
}

/// Control bytes and invisible codepoints, counted.
fn count_control(s: &str) -> usize {
    s.bytes().filter(|b| b.is_ascii_control()).count()
        + s.chars()
            .filter(|c| {
                let cp = *c as u32;
                (0x80..=0x9f).contains(&cp) || is_invisible(cp)
            })
            .count()
}

/// The bytes spelled so a terminal cannot act on them (a literal backslash shows as `\\x5c`, so an
/// escaped sequence is never mistaken for the raw byte it replaces).
fn dump(s: &str) -> String {
    let mut out = String::new();
    for b in s.as_bytes() {
        match b {
            b'\\' => out.push_str("\\x5c"),
            0x20..=0x7e => out.push(*b as char),
            _ => out.push_str(&format!("\\x{b:02x}")),
        }
    }
    out
}

// ---- the two policies: hostile names, and the same shape clean ------------------------

fn schema(hostile: bool) -> Schema {
    let (kind, key_f, int_f, txt_f) = if hostile {
        (KIND, KEY_FIELD, INT_FIELD, TXT_FIELD)
    } else {
        (CLEAN_KIND, CLEAN_KEY_FIELD, CLEAN_INT_FIELD, CLEAN_TXT_FIELD)
    };
    let mut s = Schema::new();
    s.declare_time_unit(TimeUnit::Millis);
    s.add_kind(
        kind,
        &[(key_f, Sort::Entity), (int_f, Sort::Int), (txt_f, Sort::Text)],
    )
    .unwrap_or_else(|e| panic!("panic-ok: fixture schema, names are compile-time constants: {e}"));
    s
}

/// A keyed `forbid` over one guard, with the rule id hostile or clean.
fn policy(hostile: bool) -> Policy {
    let mut p = Policy::new(schema(hostile));
    let int_f = if hostile { INT_FIELD } else { CLEAN_INT_FIELD };
    let key_f = if hostile { KEY_FIELD } else { CLEAN_KEY_FIELD };
    let guard_name = if hostile { name("GUARD") } else { "guard".to_string() };
    let g = p.add_guard(
        guard_name.as_str(),
        g_cmp(g_field(int_f), CmpOp::Eq, g_lit(Value::Int(1))),
    );
    p.add_rule(
        Rule::new(if hostile { RULE_ID } else { CLEAN_RULE_ID }, Mode::Forbid, pattern::test(g))
            .on_kind(0)
            .partitioned(&[key_f], &[]),
    );
    p
}

/// A pool too small to admit the hostile text, so the value travels verbatim as
/// `Value::UninternedText` — the only way caller text reaches a payload whole.
fn tight_pool() -> TextIntern {
    TextIntern::with_limits(1, 96)
}

fn key_value(hostile: bool) -> Value {
    Value::Entity(if hostile { name("KEY") } else { "key-one".to_string() })
}

fn event_text(pool: &mut TextIntern, hostile: bool) -> Value {
    let text = if hostile { name("EVTTEXT") } else { "plain-text".to_string() };
    pool.candidate(text.as_str())
}

fn event(key: Value, txt: Value) -> Event {
    Event::new(0, vec![key, Value::Int(1), txt])
}

fn append_two(schema: &Schema, st: &mut Store, pool: &mut TextIntern, hostile: bool) {
    // Exactly ONE committed event for the key: the tail is the bare-word factor `Test(g)`, so the
    // key's own word must be that one event for the rule to match and deny.
    let txt = event_text(pool, hostile);
    st.append_fields(schema, 0, &[key_value(hostile), Value::Int(1), txt])
        .unwrap_or_else(|e| panic!("panic-ok: fixture append, schema is the fixture's own: {e:?}"));
}

// ---- arm 1: load-time refusal prose --------------------------------------------------

#[test]
fn a_load_refusal_names_its_rule_and_its_names_without_control_bytes() {
    let mut bad = Vec::new();
    let mut sw = Sweep { paths: 0, raw: 0, offenders: Vec::new() };

    // Duplicate rule id — the duplicate-id check's own surface, and the one that puts a hostile id into prose.
    let mut p = policy(true);
    p.add_rule(Rule::new(RULE_ID, Mode::Forbid, pattern::test(0)));
    let out = load(&p, &Caps::default(), 64);
    assert_eq!(out.refusals.len(), 1, "the duplicate must still be refused: {:?}", out.refusals);
    for r in &out.refusals {
        sw.check("refusal/display", &format!("{r}"), &mut bad);
        sw.check("refusal/measured", &r.measured, &mut bad);
        sw.check("refusal/cap", &r.cap, &mut bad);
        sw.check("refusal/note", &r.note, &mut bad);
        sw.check("refusal/rule_id", &r.rule_id, &mut bad);
    }

    // A key coordinate the candidate kind does not declare: coordinate name and kind name.
    let coord = name("KEYCOORD");
    let rule2 = name("RULE");
    let mut p2 = Policy::new(schema(true));
    let g2 = p2.add_guard("ok", g_cmp(g_field(INT_FIELD), CmpOp::Eq, g_lit(Value::Int(1))));
    p2.add_rule(
        Rule::new(rule2.as_str(), Mode::Forbid, pattern::test(g2))
            .on_kind(0)
            .partitioned(&[coord.as_str()], &[]),
    );
    for r in &load(&p2, &Caps::default(), 64).refusals {
        sw.check("partition-scope/measured", &r.measured, &mut bad);
        sw.check("partition-scope/cap", &r.cap, &mut bad);
    }

    // A `fed by` coordinate that is not one of the keys.
    let feed = name("FEEDCOORD");
    let rule3 = name("RULE");
    let mut p3 = Policy::new(schema(true));
    let g3 = p3.add_guard("ok", g_cmp(g_field(INT_FIELD), CmpOp::Eq, g_lit(Value::Int(1))));
    p3.add_rule(
        Rule::new(rule3.as_str(), Mode::Forbid, pattern::test(g3))
            .on_kind(0)
            .partitioned(&[KEY_FIELD], &[feed.as_str()]),
    );
    for r in &load(&p3, &Caps::default(), 64).refusals {
        sw.check("feed-scope/measured", &r.measured, &mut bad);
        sw.check("feed-scope/cap", &r.cap, &mut bad);
    }

    // A `key.<field>` atom outside this rule's key tuple (the guard message is embedded here too).
    let keyref = name("KEYREF");
    let rule4 = name("RULE");
    let mut p4 = Policy::new(schema(true));
    let g4 = p4.add_guard("ok", g_cmp(g_key_field(keyref.as_str()), CmpOp::Eq, g_lit(Value::Int(1))));
    p4.add_rule(
        Rule::new(rule4.as_str(), Mode::Forbid, pattern::test(g4))
            .on_kind(0)
            .partitioned(&[KEY_FIELD], &[]),
    );
    for r in &load(&p4, &Caps::default(), 64).refusals {
        sw.check("key-ref-scope/measured", &r.measured, &mut bad);
        sw.check("key-ref-scope/cap", &r.cap, &mut bad);
    }

    sw.report("load-refusals");
    assert!(bad.is_empty(), "LOAD REFUSAL INJECTION RED:\n{}", bad.join("\n"));
}

// ---- arm 2: schema-level and ingest-level refusal prose -------------------------------

#[test]
fn a_schema_or_store_refusal_names_its_names_without_control_bytes() {
    let mut bad = Vec::new();
    let mut sw = Sweep { paths: 0, raw: 0, offenders: Vec::new() };

    let mut s = schema(true);
    let dup = s.add_kind(KIND, &[(KEY_FIELD, Sort::Entity)]).unwrap_err();
    sw.check("schema/duplicate-kind", &dup, &mut bad);
    let given = name("GIVEN");
    let unknown = s.build_event(KIND, &[(given.as_str(), Value::Int(1))]).unwrap_err();
    sw.check("schema/unknown-field", &unknown, &mut bad);
    let arity = s.check_fields(0, &[Value::Int(1)]).unwrap_err();
    sw.check("schema/arity", &arity, &mut bad);
    let mut pool = tight_pool();
    let odd = event_text(&mut pool, true);
    let sort = s.check_fields(0, &[odd, Value::Int(1), Value::Int(1)]).unwrap_err();
    sw.check("schema/sort", &sort, &mut bad);

    // The same prose arriving through the store's append refusal.
    let mut st = Store::new(8);
    let e = st.append(&s, &Event::new(0, vec![Value::Int(1)])).unwrap_err();
    let prose = match e {
        jtl0::store::StoreError::MalformedEvent(text) => text,
        other => format!("{other:?}"),
    };
    sw.check("store/malformed-event", &prose, &mut bad);

    sw.report("schema-and-ingest");
    assert!(bad.is_empty(), "SCHEMA / INGEST REFUSAL INJECTION RED:\n{}", bad.join("\n"));
}

// ---- arm 3: the guard compiler's error ------------------------------------------------

#[test]
fn a_guard_compile_error_names_its_names_without_control_bytes() {
    let mut bad = Vec::new();
    let mut sw = Sweep { paths: 0, raw: 0, offenders: Vec::new() };
    let s = schema(true);
    let guard_name = name("GUARD");
    let missing = name("MISSINGFIELD");
    let g = guard::Guard::new(
        0,
        guard_name.as_str(),
        g_cmp(g_field(missing.as_str()), CmpOp::Eq, g_lit(Value::Int(1))),
    );
    let e = guard::compile(&g, &s).unwrap_err();
    sw.check("guard-compile/display", &format!("{e}"), &mut bad);
    sw.report("guard-compile");
    println!("  message: {}", dump(&format!("{e}")));
    assert!(bad.is_empty(), "GUARD COMPILE INJECTION RED:\n{}", bad.join("\n"));
}

// ---- arm 4: the denial payload, warm and cold -----------------------------------------

#[test]
fn a_denial_payload_carries_no_control_bytes_in_its_reason_or_its_ids() {
    let mut bad = Vec::new();
    let mut sw = Sweep { paths: 0, raw: 0, offenders: Vec::new() };
    let mut pool = tight_pool();
    let p = policy(true);
    let out = load(&p, &Caps::default(), 64);
    assert!(out.accepted(), "the hostile-name policy must still load: {:?}", out.refusals);
    let l = out.loaded;
    let s = schema(true);

    let mut st = Store::new(64);
    append_two(&s, &mut st, &mut pool, true);
    let cand = event(key_value(true), event_text(&mut pool, true));
    let mut rep = Report::new();

    let cold = decide(l.rule(RULE_ID).expect("rule"), &l, &st, &cand, 100_000, &mut rep);
    let mut mon = Monitor::new(&l);
    mon.commit(&l, &st, &mut rep);
    let warm = mon.decide(&l, &st, RULE_ID, &cand, 100_000, &mut rep);

    let mut answered = 0usize;
    let mut asked = 0usize;
    for (path, v) in [("cold", &cold), ("warm", &warm)] {
        asked += 1;
        match v {
            Verdict::Deny(d) => {
                answered += 1;
                sw.check(&format!("denial-{path}/reason"), &d.reason, &mut bad);
                sw.check(&format!("denial-{path}/rule_id"), &d.rule_id, &mut bad);
                sw.check(&format!("denial-{path}/witness.rule_id"), &d.witness.rule_id, &mut bad);
                println!(
                    "  {path}: payload {} B, positions {:?}, elided {}, ceiling {} B",
                    d.bytes(),
                    d.witness.positions,
                    d.witness.positions_elided,
                    l.max_denial_payload_bytes
                );
            }
            other => panic!("a keyed `forbid` over a matching key must deny ({path}): {other:?}"),
        }
    }
    sw.report("denial-payload");
    println!("  answer rate: {answered}/{asked} asked rules answered with a verdict");
    assert!(bad.is_empty(), "DENIAL PAYLOAD INJECTION RED:\n{}", bad.join("\n"));
}

// ---- arm 5: the decide path's refusal notes -------------------------------------------

#[test]
fn a_decide_refusal_note_names_the_key_and_the_ids_without_control_bytes() {
    let mut bad = Vec::new();
    let mut sw = Sweep { paths: 0, raw: 0, offenders: Vec::new() };
    let mut pool = tight_pool();
    let p = policy(true);
    let l = load(&p, &Caps::default(), 64).loaded;
    let s = schema(true);

    // The key-cap refusal: the note renders the refused key. The fallback scan tier is armed by
    // default, so it has to be declined for the ask to reach the note that renders the key.
    let caps = Caps { max_keys_per_rule: 1, max_fallback_scan_bytes_per_rule: 0, ..Caps::default() };
    let l2 = load(&p, &caps, 64).loaded;
    let mut st2 = Store::new(64);
    let mut rep2 = Report::new();
    for k in [key_value(true), Value::Entity(name("KEY2"))] {
        let txt = event_text(&mut pool, true);
        st2.append_fields(&s, 0, &[k, Value::Int(1), txt])
            .unwrap_or_else(|e| panic!("panic-ok: fixture append: {e:?}"));
    }
    let mut mon2 = Monitor::new(&l2);
    mon2.commit(&l2, &st2, &mut rep2);
    let mut answered = 0usize;
    let mut asked = 0usize;
    let mut refused = 0usize;
    for k in [key_value(true), Value::Entity(name("KEY3"))] {
        asked += 1;
        let txt = event_text(&mut pool, true);
        let v = mon2.decide(&l2, &st2, RULE_ID, &event(k, txt), 100_000, &mut rep2);
        if let Verdict::Uncertified(u) = &v {
            sw.check("key-cap/note", &u.note, &mut bad);
            sw.check("key-cap/measured", &u.measured, &mut bad);
            sw.check("key-cap/cap", &u.cap, &mut bad);
            sw.check("key-cap/rule_id", &u.rule_id, &mut bad);
            refused += 1;
        } else {
            answered += 1;
        }
    }
    assert!(refused > 0, "no over-cap ask reached the refusal that renders the key: {answered}/{asked} answered");

    // The unknown-rule note: it lists the loaded ids, and they are the hostile ones.
    let cand = event(key_value(true), event_text(&mut pool, true));
    let v = mon2.decide(&l2, &st2, "not-loaded", &cand, 100_000, &mut rep2);
    if let Verdict::Uncertified(u) = &v {
        sw.check("unknown-rule/note", &u.note, &mut bad);
    } else {
        panic!("an ask for an unloaded id must be refused, not answered: {v:?}");
    }

    sw.report("decide-notes");
    println!("  answer rate: {answered}/{asked} over-cap asks still answered with a verdict");
    assert!(bad.is_empty(), "DECIDE NOTE INJECTION RED:\n{}", bad.join("\n"));
}

// ---- arm 6: the run report's own status lines -----------------------------------------

#[test]
fn a_report_status_line_keeps_one_line_per_counter_whatever_the_rule_id_says() {
    // The disarm disclosure is the one `Report` line that carries a rule id. An id holding a
    // newline used to split it and forge an extra line in the operator's status output.
    let hostile = load(&timed_policy(true), &disarm_caps(), 8_001);
    let clean = load(&timed_policy(false), &disarm_caps(), 8_001);
    assert_eq!(
        hostile.refusals.len(),
        clean.refusals.len(),
        "the hostile-name load must refuse nothing the clean-name load does not: {:?}",
        hostile.refusals
    );
    assert_eq!(
        hostile.report.key_state_disarms.len(),
        clean.report.key_state_disarms.len(),
        "the two loads must produce the same disclosure, or the line counts prove nothing"
    );
    assert!(
        !clean.report.key_state_disarms.is_empty(),
        "the baseline emitted no disarm line, so this arm would prove nothing"
    );
    let h = hostile.report.to_string();
    let c = clean.report.to_string();
    let mut bad = Vec::new();
    let mut sw = Sweep { paths: 0, raw: 0, offenders: Vec::new() };
    sw.check_layout("report/full", &h, &c, &mut bad);
    for line in h.lines().filter(|l| l.contains("key_state_disarm")) {
        sw.check("report/key_state_disarm-line", line, &mut bad);
    }
    // The id is there, in its escaped form, and nowhere raw.
    assert!(h.contains(&escape_control(RULE_ID)), "the disclosure must still name the rule");
    assert!(!h.contains(RULE_ID), "the raw id must not appear in the status output");
    assert_eq!(h.lines().count(), c.lines().count(), "a rule id must not add a line to the report");
    sw.report("report-status");
    assert!(bad.is_empty(), "REPORT STATUS INJECTION RED:\n{}", bad.join("\n"));
}

fn disarm_caps() -> Caps {
    Caps {
        max_horizon: 8_192,
        max_keys_per_rule: 8,
        max_key_state_bytes_per_rule: 0,
        max_key_state_bytes_per_timed_rule: 0,
        max_time_window: Some(4096),
        ..Caps::default()
    }
}

/// The same policy carrying `within(T)`, which is the posture that emits the disarm disclosure.
fn timed_policy(hostile: bool) -> Policy {
    let mut p = policy(hostile);
    let g = 0;
    let r = p.rules.last_mut().expect("one rule");
    r.tail = pattern::past(1, 4, g);
    r.time_extent = Some(128);
    p
}

// ---- arm 7: the AST renderer ----------------------------------------------------------

#[test]
fn a_rendered_policy_escapes_its_names_and_keeps_its_item_layout() {
    let pool = TextIntern::new();
    let hostile = jtl0::render::render_policy(&policy(true), &pool);
    let clean = jtl0::render::render_policy(&policy(false), &pool);
    let mut bad = Vec::new();
    let mut sw = Sweep { paths: 0, raw: 0, offenders: Vec::new() };
    sw.check_layout("render-policy/item-count", &hostile, &clean, &mut bad);
    // Same number of items: the renderer's own structure survives, the caller's newlines do not.
    assert_eq!(
        hostile.lines().count(),
        clean.lines().count(),
        "a hostile name added an item line to the rendered policy:\n{}",
        dump(&hostile)
    );
    for n in [KIND, KEY_FIELD, INT_FIELD, TXT_FIELD, RULE_ID] {
        assert!(
            hostile.contains(&escape_control(n)),
            "the rendered policy must carry `{}` in escaped form",
            dump(n)
        );
        assert!(!hostile.contains(n), "the rendered policy must not carry `{}` raw", dump(n));
    }
    sw.report("policy-source");
    println!("  rendered (hostile): {}", dump(&hostile));
    assert!(bad.is_empty(), "POLICY SOURCE INJECTION RED:\n{}", bad.join("\n"));
}

// ---- arm 8: legal-but-odd text is still legal ----------------------------------------

#[test]
fn odd_names_and_key_text_still_load_append_and_decide_with_no_new_refusal() {
    // The fix is at the rendering boundary only. Nothing here may become a refusal, and the
    // hostile-name policy must answer exactly what the clean-twin policy answers.
    let hostile = load(&policy(true), &Caps::default(), 64);
    let clean = load(&policy(false), &Caps::default(), 64);
    assert!(hostile.accepted(), "the hostile-name policy was refused: {:?}", hostile.refusals);
    assert!(clean.accepted(), "the clean twin was refused: {:?}", clean.refusals);
    assert_eq!(hostile.refusals.len(), 0, "no new load refusal may appear");
    assert_eq!(hostile.report.refusals, clean.report.refusals);

    let mut answered = 0usize;
    let mut asked = 0usize;
    for (l, s, hostile_flag) in [(&clean.loaded, schema(false), false), (&hostile.loaded, schema(true), true)] {
        let mut pool = tight_pool();
        let mut st = Store::new(64);
        append_two(&s, &mut st, &mut pool, hostile_flag);
        let cand = event(key_value(hostile_flag), event_text(&mut pool, hostile_flag));
        let mut rep = Report::new();
        let id = if hostile_flag { RULE_ID } else { CLEAN_RULE_ID };
        let cold = decide(l.rule(id).expect("rule"), l, &st, &cand, 100_000, &mut rep);
        let mut mon = Monitor::new(l);
        mon.commit(l, &st, &mut rep);
        let warm = mon.decide(l, &st, id, &cand, 100_000, &mut rep);
        asked += 2;
        for v in [&cold, &warm] {
            match v {
                Verdict::Deny(d) => {
                    answered += 1;
                    assert_eq!(d.witness.positions.len(), 1, "the citation is still a position");
                    assert_eq!(d.witness.positions_elided, 0, "the ceiling did not bite here");
                }
                other => panic!("the hostile-name route answered {other:?} where the shape denies"),
            }
        }
        assert_eq!(cold, warm, "warm and cold must agree either way");
        assert_eq!(rep.refusals, 0, "no decide-path refusal either");
    }
    println!(
        "INJECTION no-new-refusal: loads accepted 2/2, answer rate {answered}/{asked} \
         (hostile names answer exactly what clean names answer)"
    );
}

// ---- arm 9: the escape itself is injective and visible --------------------------------

#[test]
fn the_escape_distinguishes_a_real_control_byte_from_the_letters_that_spell_it() {
    // This is the arm that pins the escaping rule, not just its effect: `a` + a real newline and
    // `a` + `\\` + `nb` must not render alike, which is why `\\` is escaped first.
    let real = escape_control("a\nb");
    let typed = escape_control("a\\nb");
    assert_eq!(real, "a\\nb", "a real newline renders as the two characters \\ n");
    assert_eq!(typed, "a\\\\nb", "a literal backslash renders doubled, so the two cannot collide");
    assert_ne!(real, typed, "INJECTION ESCAPE RED: `a<newline>b` and `a\\nb` render identically");

    // Identity on ordinary text: the reason no pinned rendering byte anywhere else in the suite
    // moves.
    assert_eq!(escape_control("rule-42"), "rule-42");
    assert_eq!(escape_control("text#7"), "text#7");
    assert_eq!(escape_control(""), "");

    // Every class the finding names, spelled visibly, and the result itself carries no raw byte.
    for (src, want) in [
        ("\n", "\\n"),
        ("\t", "\\t"),
        ("\r", "\\r"),
        ("\u{1b}[31m", "\\x1b[31m"),
        ("\u{7f}", "\\x7f"),
        ("\u{1}", "\\x01"),
        ("\u{85}", "\\u{85}"),
        ("\u{200b}", "\\u{200b}"),
        ("\u{202e}", "\\u{202e}"),
        ("\u{2066}", "\\u{2066}"),
        ("\u{feff}", "\\u{feff}"),
    ] {
        assert_eq!(escape_control(src), want, "escape of {:?} must be visible", src);
    }
    let all = escape_control("\n\t\u{1b}[0m\u{7f}\u{200b}\u{202e}a\\b");
    assert!(raw_control(&all).is_empty(), "the escaped form must itself be inert: {}", dump(&all));
    assert_eq!(escape_control("\\"), "\\\\", "a lone backslash doubles: it is the escape marker");

    // A longer hostile id: escaping grows bytes (that is the cost, and the payload ceiling still
    // bounds it — arm 4 prints the payload beside the ceiling).
    let id = escape_control(RULE_ID);
    assert!(id.len() > RULE_ID.len(), "escaping grows the rendered bytes");
    assert!(raw_control(&id).is_empty(), "the escaped id must carry no raw control byte");
    println!(
        "INJECTION escape: id {} B raw -> {} B escaped; `a<newline>b` renders {}, `a\\\\nb` renders {}",
        RULE_ID.len(),
        id.len(),
        dump(&real),
        dump(&typed)
    );
}
