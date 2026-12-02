//! Semantics differential: an independent reference interpreter for junco's documented
//! trace algebra, compared against TracePolicy::decide over exhaustively and randomly
//! generated (rule, history, candidate) triples.
//!
//! Documented semantics under test (history-syntax/src/syntax.rs):
//!   Empty={}  All=every sequence  Epsilon={[]}  Test=one event satisfying the source expr
//!   Concat=ordered product  Union(set union, [] => {})  Star  Intersect([] => All)
//!   Not=whole-language complement; RuleMode::Forbid denies when the committed history is
//!   INSIDE the tail language, Require when OUTSIDE; the head is a candidate-only pattern
//!   that supplies the rule variables.
use history_semantics::{PolicyDecision, TracePolicy, TraceRule};
use history_store::{History, Store};
use history_syntax::{
    AtomPattern, Comparison, Head, Pattern, Record, RegexExpr, Rule, RuleMode, TestExpr, Value,
};
use junco_policy::{
    fields::{ACTION, CLASS, LABEL, PRINCIPAL, RESOURCE},
    Action, RulePolicy, RuleSet,
};
use std::sync::Arc;

#[derive(PartialEq, Clone, Copy)]
enum Decided {
    Grant,
    Deny,
}

trait CloneDecided {
    fn clone_decided(&self) -> Decided;
}

impl CloneDecided for PolicyDecision {
    fn clone_decided(&self) -> Decided {
        if matches!(self, PolicyDecision::Deny { .. }) {
            Decided::Deny
        } else {
            Decided::Grant
        }
    }
}

fn act(s: &str) -> Action {
    match s {
        "read" => Action::Read,
        "edit" => Action::Edit,
        "release" => Action::Release,
        _ => Action::Remove,
    }
}

// ---------------------------------------------------------------- reference model
#[derive(Clone, Debug, PartialEq)]
enum Pat {
    Const(i64),
    Var(String),
    Act(&'static str),
}

#[derive(Clone, Debug)]
struct Atom {
    field: &'static str,
    cmp: Comparison,
    pat: Pat,
}

#[derive(Clone, Debug)]
enum Spec {
    Empty,
    All,
    Epsilon,
    Test(Vec<Atom>, bool), // and=true, or=false
    Union(Vec<Spec>),
    Concat(Vec<Spec>),
    Star(Box<Spec>),
    Intersect(Vec<Spec>),
    Not(Box<Spec>),
}

#[derive(Clone, Debug, Default)]
struct Ev {
    principal: Option<i64>,
    action: Option<String>,
    class: Option<i64>,
    label: Option<String>,
    resource: Option<i64>,
}

fn field_of(e: &Ev, f: &'static str) -> Option<Value> {
    match f {
        PRINCIPAL => e.principal.map(Value::Int),
        ACTION => e.action.clone().map(Value::Str),
        CLASS => e.class.map(Value::Int),
        LABEL => e.label.clone().map(Value::Str),
        RESOURCE => e.resource.map(Value::Int),
        _ => None,
    }
}

impl Spec {
    fn size(&self) -> usize {
        1 + match self {
            Spec::Union(v) | Spec::Concat(v) | Spec::Intersect(v) => {
                v.iter().map(|s| s.size()).sum::<usize>()
            }
            Spec::Star(b) | Spec::Not(b) => b.size(),
            _ => 0,
        }
    }
}

/// Value equality in the reference model. junco's own comment (src/policy/mod.rs) says a
/// missing field is neither equal nor unequal, so both comparisons are false when either
/// side is absent.
fn value_eq(a: &Option<Value>, b: &Option<Value>) -> bool {
    match (a, b) {
        (Some(x), Some(y)) => x == y,
        _ => false,
    }
}

fn holds(
    e: &Ev,
    atoms: &[Atom],
    bindings: &std::collections::HashMap<String, Value>,
    and: bool,
) -> bool {
    let one = |a: &Atom| -> bool {
        let want = match &a.pat {
            Pat::Const(v) => Some(Value::Int(*v)),
            Pat::Act(s) => Some(Value::Str((*s).to_owned())),
            Pat::Var(n) => bindings.get(n).cloned(),
        };
        let have = field_of(e, a.field);
        match a.cmp {
            Comparison::Eq => value_eq(&have, &want),
            // An absent field, or an unbound variable, is not "unequal" either.
            Comparison::Neq => have.is_some() && want.is_some() && !value_eq(&have, &want),
        }
    };
    if and {
        atoms.iter().all(one)
    } else {
        atoms.iter().any(one)
    }
}

/// Reference membership: does `s` accept exactly events[i..j]?
fn accepts(
    s: &Spec,
    events: &[Ev],
    i: usize,
    j: usize,
    b: &std::collections::HashMap<String, Value>,
) -> bool {
    match s {
        Spec::Empty => false,
        Spec::Epsilon => i == j,
        Spec::All => true,
        Spec::Test(atoms, and) => i + 1 == j && holds(&events[i], atoms, b, *and),
        Spec::Union(v) => v.iter().any(|k| accepts(k, events, i, j, b)),
        Spec::Intersect(v) => v.iter().all(|k| accepts(k, events, i, j, b)),
        Spec::Not(k) => !accepts(k, events, i, j, b),
        Spec::Concat(parts) => concat_accepts(parts, events, i, j, 0, b),
        Spec::Star(inner) => {
            // reachable end positions by repeated concatenation of inner
            let mut reach = vec![vec![false; events.len() + 1]; events.len() + 1];
            reach[i][i] = true;
            let mut frontier = vec![i];
            while let Some(p) = frontier.pop() {
                for q in p..=events.len() {
                    if q != p && accepts(inner, events, p, q, b) && !reach[i][q] {
                        reach[i][q] = true;
                        frontier.push(q);
                    }
                }
            }
            reach[i][j]
        }
    }
}

fn concat_accepts(
    parts: &[Spec],
    events: &[Ev],
    i: usize,
    j: usize,
    k: usize,
    b: &std::collections::HashMap<String, Value>,
) -> bool {
    if k == parts.len() {
        return i == j;
    }
    for s in i..=j {
        if accepts(&parts[k], events, i, s, b) && concat_accepts(parts, events, s, j, k + 1, b) {
            return true;
        }
    }
    false
}

// ------------------------------------------------------- spec -> junco surface value
fn to_pattern(p: &Pat) -> Pattern {
    match p {
        Pat::Const(v) => Pattern::constant(*v),
        Pat::Act(s) => Pattern::constant(act(s)),
        Pat::Var(n) => Pattern::variable(n.clone()),
    }
}

fn to_expr(s: &Spec) -> RegexExpr {
    match s {
        Spec::Empty => RegexExpr::empty(),
        Spec::All => RegexExpr::all(),
        Spec::Epsilon => RegexExpr::epsilon(),
        Spec::Test(atoms, and) => {
            let terms: Vec<TestExpr> = atoms
                .iter()
                .map(|a| TestExpr::atom(a.cmp, AtomPattern::new(a.field, to_pattern(&a.pat))))
                .collect();
            RegexExpr::test(if *and {
                TestExpr::and(terms)
            } else {
                TestExpr::or(terms)
            })
        }
        Spec::Union(v) => RegexExpr::union(v.iter().map(to_expr)),
        Spec::Concat(v) => RegexExpr::concat(v.iter().map(to_expr)),
        Spec::Star(b) => RegexExpr::star(to_expr(b)),
        Spec::Intersect(v) => RegexExpr::intersect(v.iter().map(to_expr)),
        Spec::Not(b) => RegexExpr::complement(to_expr(b)),
    }
}

fn engine_verdict(
    mode: RuleMode,
    head: &[(&'static str, Pat)],
    tail: &Spec,
    events: &[Ev],
    candidate: &Ev,
) -> (bool, String) {
    let store = Arc::new(Store::new(5).unwrap());
    let mut history = History::new(Arc::clone(&store)).unwrap();
    for e in events {
        if let Err(err) = history.push(to_record(e)) {
            return (false, format!("push rejected: {err:?}"));
        }
    }
    let head_pat = head
        .iter()
        .map(|(f, p)| (*f, to_pattern(p)))
        .collect::<Vec<_>>();
    let rule = Rule::new(mode, Head::new(head_pat), to_expr(tail));
    let mut policy = match TracePolicy::new(
        store,
        [TraceRule::new(rule, |_: &Record| ("D".into(), Vec::new()))],
    ) {
        Ok(p) => p,
        Err(e) => return (false, format!("compile rejected: {e:?}")),
    };
    match policy.decide(&history, &to_record(candidate)) {
        Ok(PolicyDecision::Deny { .. }) => (true, "engine=Deny".into()),
        Ok(PolicyDecision::Grant) => (false, "engine=Grant".into()),
        Err(e) => (false, format!("engine ERROR {e:?}")),
    }
}

fn to_record(e: &Ev) -> Record {
    let mut fields: Vec<(&str, Value)> = Vec::new();
    if let Some(v) = e.principal {
        fields.push((PRINCIPAL, Value::Int(v)));
    }
    if let Some(a) = &e.action {
        fields.push((ACTION, act(a).into()));
    }
    if let Some(v) = e.class {
        fields.push((CLASS, Value::Int(v)));
    }
    if let Some(v) = e.label.clone() {
        fields.push((LABEL, Value::Str(v)));
    }
    if let Some(v) = e.resource {
        fields.push((RESOURCE, Value::Int(v)));
    }
    Record::new(fields)
}

/// The public wrapper path: `could_fire` head filter + one TracePolicy per candidate.
fn wrapper_verdict(
    mode: RuleMode,
    head: &[(&'static str, Pat)],
    tail: &Spec,
    events: &[Ev],
    candidate: &Ev,
) -> (bool, String) {
    let store = Arc::new(Store::new(5).unwrap());
    let mut history = History::new(Arc::clone(&store)).unwrap();
    for e in events {
        if let Err(err) = history.push(to_record(e)) {
            return (false, format!("push rejected: {err:?}"));
        }
    }
    let head_pat = head
        .iter()
        .map(|(f, p)| (*f, to_pattern(p)))
        .collect::<Vec<_>>();
    let rule = Rule::new(mode, Head::new(head_pat), to_expr(tail));
    let policy = RulePolicy::new().rule(RuleSet::new(vec![TraceRule::new(rule, |_: &Record| {
        ("D".into(), Vec::new())
    })]));
    match policy.decide(&history, &to_record(candidate)) {
        Some(_) => (true, "wrapper=Deny".into()),
        None => (false, "wrapper=Grant".into()),
    }
}

/// Reference verdict.
fn oracle_verdict(
    mode: RuleMode,
    head: &[(&'static str, Pat)],
    tail: &Spec,
    events: &[Ev],
    candidate: &Ev,
) -> Result<bool, String> {
    let mut bindings: std::collections::HashMap<String, Value> = std::collections::HashMap::new();
    for (f, p) in head {
        let have = field_of(candidate, f);
        match p {
            Pat::Const(v) => {
                if !value_eq(&have, &Some(Value::Int(*v))) {
                    return Ok(false); // head does not select this candidate
                }
            }
            Pat::Act(s) => {
                if !value_eq(&have, &Some(Value::Str((*s).to_owned()))) {
                    return Ok(false);
                }
            }
            Pat::Var(n) => match have {
                Some(v) => {
                    bindings.insert(n.clone(), v);
                }
                None => return Err("head variable on an absent candidate field".into()),
            },
        }
    }
    let inside = accepts(tail, events, 0, events.len(), &bindings);
    Ok(match mode {
        RuleMode::Forbid => inside,
        RuleMode::Require => !inside,
    })
}

// ------------------------------------------------------------------- test corpora
fn atoms2() -> Vec<Vec<Atom>> {
    vec![
        vec![Atom {
            field: CLASS,
            cmp: Comparison::Eq,
            pat: Pat::Const(0),
        }],
        vec![Atom {
            field: CLASS,
            cmp: Comparison::Eq,
            pat: Pat::Const(1),
        }],
        vec![Atom {
            field: CLASS,
            cmp: Comparison::Neq,
            pat: Pat::Const(0),
        }],
        vec![Atom {
            field: PRINCIPAL,
            cmp: Comparison::Eq,
            pat: Pat::Var("p".into()),
        }],
    ]
}

fn build_specs(depth: usize, limit: usize) -> Vec<Spec> {
    let mut out: Vec<Spec> = vec![Spec::Empty, Spec::Epsilon, Spec::All];
    for a in atoms2() {
        out.push(Spec::Test(vec![a[0].clone()], true));
        out.push(Spec::Test(a, false));
    }
    if depth > 0 {
        let subs = build_specs(depth - 1, limit);
        for s in subs.clone() {
            out.push(Spec::Star(Box::new(s.clone())));
            out.push(Spec::Not(Box::new(s.clone())));
        }
        for a in subs.clone() {
            for b in subs.clone() {
                out.push(Spec::Union(vec![a.clone(), b.clone()]));
                out.push(Spec::Concat(vec![a.clone(), b.clone()]));
                out.push(Spec::Intersect(vec![a.clone(), b.clone()]));
            }
        }
    }
    out.retain(|s| s.size() <= limit);
    out
}

fn small_histories() -> Vec<Vec<Ev>> {
    let e0 = Ev {
        principal: Some(0),
        action: Some("read".into()),
        class: Some(0),
        label: None,
        resource: Some(0),
    };
    let e1 = Ev {
        principal: Some(1),
        action: Some("edit".into()),
        class: Some(1),
        label: None,
        resource: Some(0),
    };
    let mut out = vec![
        vec![],
        vec![e0.clone()],
        vec![e1.clone()],
        vec![e0.clone(), e1.clone()],
        vec![e1.clone(), e0.clone()],
        vec![e0.clone(), e0.clone()],
        vec![e1.clone(), e1.clone(), e1.clone()],
    ];
    out.push(vec![
        Ev {
            principal: Some(0),
            action: Some("read".into()),
            class: None,
            label: None,
            resource: Some(0),
        },
        e1.clone(),
    ]);
    out
}

/// Longer committed histories (up to 6 events, mixed classes/principals).
fn big_histories() -> Vec<Vec<Ev>> {
    let e = |p: i64, a: &str, c: i64| Ev {
        principal: Some(p),
        action: Some(a.into()),
        class: Some(c),
        label: None,
        resource: Some(0),
    };
    vec![
        vec![
            e(0, "read", 0),
            e(1, "edit", 1),
            e(0, "read", 2),
            e(2, "release", 0),
            e(1, "edit", 1),
        ],
        vec![
            e(0, "edit", 1),
            e(0, "edit", 1),
            e(0, "edit", 1),
            e(0, "edit", 1),
            e(0, "read", 0),
            e(0, "read", 0),
        ],
        vec![
            e(1, "read", 1),
            e(2, "edit", 2),
            e(1, "read", 1),
            e(2, "edit", 2),
            e(1, "read", 1),
        ],
        vec![
            e(0, "read", 0),
            e(1, "edit", 1),
            e(0, "read", 0),
            e(1, "edit", 1),
            e(0, "read", 0),
            e(1, "edit", 1),
        ],
    ]
}

fn candidates() -> Vec<Ev> {
    vec![
        Ev {
            principal: Some(0),
            action: Some("edit".into()),
            class: Some(0),
            label: None,
            resource: Some(0),
        },
        Ev {
            principal: Some(1),
            action: Some("edit".into()),
            class: Some(1),
            label: None,
            resource: Some(0),
        },
        Ev {
            principal: Some(0),
            action: Some("read".into()),
            class: Some(0),
            label: None,
            resource: Some(0),
        },
        Ev {
            principal: None,
            action: Some("edit".into()),
            class: Some(0),
            label: None,
            resource: Some(0),
        },
    ]
}

fn heads() -> Vec<Vec<(&'static str, Pat)>> {
    vec![
        vec![(ACTION, Pat::Act("edit"))],
        vec![
            (PRINCIPAL, Pat::Var("p".into())),
            (ACTION, Pat::Act("edit")),
        ],
        vec![(CLASS, Pat::Const(0))],
        vec![(PRINCIPAL, Pat::Var("p".into()))],
    ]
}

/// Documented corner cases, printed side by side: engine vs reference vs the docs.
fn edge() {
    let cls = |v: i64| Atom {
        field: CLASS,
        cmp: Comparison::Eq,
        pat: Pat::Const(v),
    };
    let cls_neq = |v: i64| Atom {
        field: CLASS,
        cmp: Comparison::Neq,
        pat: Pat::Const(v),
    };
    let cases: Vec<(
        &str,
        RuleMode,
        Vec<(&'static str, Pat)>,
        Spec,
        Vec<Ev>,
        Ev,
        &str,
    )> = vec![
        (
            "Intersect([]) is documented as the universal language",
            RuleMode::Forbid,
            vec![(ACTION, Pat::Act("edit"))],
            Spec::Intersect(vec![]),
            vec![],
            candidates().remove(0),
            "Forbid of the universal language denies everything",
        ),
        (
            "Union([]) is documented as the empty language",
            RuleMode::Forbid,
            vec![(ACTION, Pat::Act("edit"))],
            Spec::Union(vec![]),
            vec![],
            candidates().remove(0),
            "Forbid of {} never denies",
        ),
        (
            "Concat([]) is documented as epsilon",
            RuleMode::Forbid,
            vec![(ACTION, Pat::Act("edit"))],
            Spec::Concat(vec![]),
            vec![],
            candidates().remove(0),
            "Forbid denies only when the history is empty",
        ),
        (
            "Concat([]) with a non-empty history",
            RuleMode::Forbid,
            vec![(ACTION, Pat::Act("edit"))],
            Spec::Concat(vec![]),
            small_histories()[1].clone(),
            candidates().remove(0),
            "should not deny",
        ),
        (
            "Not(All) = empty language",
            RuleMode::Forbid,
            vec![(ACTION, Pat::Act("edit"))],
            Spec::Not(Box::new(Spec::All)),
            small_histories()[1].clone(),
            candidates().remove(0),
            "never denies",
        ),
        (
            "Star(Empty) = epsilon",
            RuleMode::Forbid,
            vec![(ACTION, Pat::Act("edit"))],
            Spec::Star(Box::new(Spec::Empty)),
            vec![],
            candidates().remove(0),
            "denies on the empty history only",
        ),
        (
            "Star(Empty) with one event",
            RuleMode::Forbid,
            vec![(ACTION, Pat::Act("edit"))],
            Spec::Star(Box::new(Spec::Empty)),
            small_histories()[1].clone(),
            candidates().remove(0),
            "does not deny",
        ),
        (
            "Test(Neq) against a field that is ABSENT in the history event",
            RuleMode::Forbid,
            vec![(ACTION, Pat::Act("edit"))],
            Spec::Test(vec![cls_neq(0)], true),
            vec![Ev {
                principal: Some(0),
                action: Some("read".into()),
                class: None,
                label: None,
                resource: Some(0),
            }],
            candidates().remove(0),
            "docs: a missing field is neither equal nor unequal => no match => no denial",
        ),
        (
            "Test(Neq) where the atom's variable is UNBOUND (not in the head)",
            RuleMode::Forbid,
            vec![(CLASS, Pat::Const(0))],
            Spec::Test(
                vec![Atom {
                    field: PRINCIPAL,
                    cmp: Comparison::Neq,
                    pat: Pat::Var("q".into()),
                }],
                true,
            ),
            small_histories()[1].clone(),
            candidates().remove(2),
            "undefined in the docs; reference treats unbound as no match",
        ),
        (
            "Test(Eq) where the atom's variable is UNBOUND",
            RuleMode::Forbid,
            vec![(CLASS, Pat::Const(0))],
            Spec::Test(
                vec![Atom {
                    field: PRINCIPAL,
                    cmp: Comparison::Eq,
                    pat: Pat::Var("q".into()),
                }],
                true,
            ),
            small_histories()[1].clone(),
            candidates().remove(2),
            "reference: no match",
        ),
        (
            "head variable on a candidate field that is absent",
            RuleMode::Forbid,
            vec![(PRINCIPAL, Pat::Var("p".into()))],
            Spec::All,
            small_histories()[1].clone(),
            candidates().remove(3),
            "reference: head does not select the candidate",
        ),
        (
            "Require with Not(Test) over one matching event",
            RuleMode::Require,
            vec![(ACTION, Pat::Act("edit"))],
            Spec::Not(Box::new(Spec::Test(vec![cls(0)], true))),
            small_histories()[1].clone(),
            candidates().remove(0),
            "history inside Not(...) => Require grants",
        ),
        (
            "Epsilon against an empty history",
            RuleMode::Forbid,
            vec![(ACTION, Pat::Act("edit"))],
            Spec::Epsilon,
            vec![],
            candidates().remove(0),
            "denies",
        ),
        (
            "All against an empty history",
            RuleMode::Require,
            vec![(ACTION, Pat::Act("edit"))],
            Spec::All,
            vec![],
            candidates().remove(0),
            "grants (history is inside All)",
        ),
        (
            "Star(Test(cls=0)) over cls=0,cls=0",
            RuleMode::Forbid,
            vec![(ACTION, Pat::Act("edit"))],
            Spec::Star(Box::new(Spec::Test(vec![cls(0)], true))),
            vec![
                small_histories()[5][0].clone(),
                small_histories()[5][1].clone(),
            ],
            candidates().remove(0),
            "whole history is inside the star => denies",
        ),
        (
            "Star(Test(cls=0)) over cls=0,cls=1",
            RuleMode::Forbid,
            vec![(ACTION, Pat::Act("edit"))],
            Spec::Star(Box::new(Spec::Test(vec![cls(0)], true))),
            small_histories()[3].clone(),
            candidates().remove(0),
            "not fully inside => no denial",
        ),
        (
            "Intersect(All, Not(Test(cls=0))) over cls=0",
            RuleMode::Forbid,
            vec![(ACTION, Pat::Act("edit"))],
            Spec::Intersect(vec![
                Spec::All,
                Spec::Not(Box::new(Spec::Test(vec![cls(0)], true))),
            ]),
            small_histories()[1].clone(),
            candidates().remove(0),
            "no denial",
        ),
        (
            "Concat(All, Test(cls=0)) over cls=1,cls=0",
            RuleMode::Forbid,
            vec![(ACTION, Pat::Act("edit"))],
            Spec::Concat(vec![Spec::All, Spec::Test(vec![cls(0)], true)]),
            small_histories()[3].clone(),
            candidates().remove(0),
            "history ends with a cls=0 event => inside => denies",
        ),
        (
            "Not(Concat(All, Test(cls=0))) over cls=1,cls=0",
            RuleMode::Require,
            vec![(ACTION, Pat::Act("edit"))],
            Spec::Not(Box::new(Spec::Concat(vec![
                Spec::All,
                Spec::Test(vec![cls(0)], true),
            ]))),
            small_histories()[3].clone(),
            candidates().remove(0),
            "history is inside the complement's negand => Require denies",
        ),
    ];
    for (label, mode, head, tail, events, cand, doc) in cases {
        let (engine, note) = engine_verdict(mode, &head, &tail, &events, &cand);
        let oracle = oracle_verdict(mode, &head, &tail, &events, &cand);
        let os = match &oracle {
            Ok(v) => {
                if *v {
                    "Deny"
                } else {
                    "Grant"
                }
            }
            Err(e) => e.as_str(),
        };
        let es = if engine { "Deny" } else { "Grant" };
        println!("  {label}");
        println!(
            "    engine={es:<6} reference={os:<32} doc: {doc}  {note}",
            note = if note.contains("rejected") || note.contains("ERROR") {
                format!("<< {note}")
            } else {
                String::new()
            }
        );
    }
}

/// Multi-rule evaluation: can an earlier rule mask a later denial, and are the
/// diagnostics from every matching rule reported?
fn multirule() {
    let forbid_on = |f: &'static str, v: i64, tag: &'static str| {
        TraceRule::new(
            Rule::new(
                RuleMode::Forbid,
                Head::new([
                    (PRINCIPAL, Pattern::variable("p")),
                    (ACTION, Pattern::constant(Action::Edit)),
                ]),
                RegexExpr::concat([
                    RegexExpr::all(),
                    RegexExpr::test(TestExpr::atom(
                        Comparison::Eq,
                        AtomPattern::new(f, Pattern::constant(v)),
                    )),
                    RegexExpr::all(),
                ]),
            ),
            move |_: &Record| (tag.to_string(), Vec::new()),
        )
    };
    let require_on = |f: &'static str, v: i64, tag: &'static str| {
        TraceRule::new(
            Rule::new(
                RuleMode::Require,
                Head::new([
                    (PRINCIPAL, Pattern::variable("p")),
                    (ACTION, Pattern::constant(Action::Edit)),
                ]),
                RegexExpr::concat([
                    RegexExpr::all(),
                    RegexExpr::test(TestExpr::atom(
                        Comparison::Eq,
                        AtomPattern::new(f, Pattern::constant(v)),
                    )),
                    RegexExpr::all(),
                ]),
            ),
            move |_: &Record| (tag.to_string(), Vec::new()),
        )
    };
    let cases: Vec<(String, Vec<TraceRule>, Vec<Ev>, Ev, String)> = vec![
        (
            "only the LATER rule matches the history".into(),
            vec![forbid_on(CLASS, 7, "A"), forbid_on(CLASS, 0, "B")],
            small_histories()[1].clone(),
            candidates().remove(0),
            "B must deny".into(),
        ),
        (
            "only the EARLIER rule matches".into(),
            vec![forbid_on(CLASS, 0, "A"), forbid_on(CLASS, 7, "B")],
            small_histories()[1].clone(),
            candidates().remove(0),
            "A must deny".into(),
        ),
        (
            "BOTH match; only the first diagnostic is reported".into(),
            vec![forbid_on(CLASS, 0, "A"), forbid_on(CLASS, 0, "B")],
            small_histories()[1].clone(),
            candidates().remove(0),
            "at least one denial".into(),
        ),
        (
            "earlier Forbid cannot be masked by a later Require that passes".into(),
            vec![forbid_on(CLASS, 0, "A"), require_on(CLASS, 0, "B")],
            small_histories()[1].clone(),
            candidates().remove(0),
            "A denies".into(),
        ),
        (
            "earlier Require (unmet) plus later Forbid (met) -> one Deny either way".into(),
            vec![require_on(CLASS, 7, "A"), forbid_on(CLASS, 0, "B")],
            small_histories()[1].clone(),
            candidates().remove(0),
            "deny".into(),
        ),
        (
            "deny counts across 8 rules, all matching".into(),
            (0..8).map(|_i| forbid_on(CLASS, 0, "F")).collect(),
            small_histories()[1].clone(),
            candidates().remove(0),
            "deny".into(),
        ),
    ];
    for (label, rules, events, cand, expect) in cases {
        let store = Arc::new(Store::new(5).unwrap());
        let mut history = History::new(Arc::clone(&store)).unwrap();
        for e in &events {
            history.push(to_record(e)).unwrap();
        }
        let n = rules.len();
        let built = TracePolicy::new(store, rules);
        let outcome = match built {
            Ok(mut p) => match p.decide(&history, &to_record(&cand)) {
                Ok(d) => Ok(d),
                Err(e) => Err(format!("decide {e:?}")),
            },
            Err(e) => Err(format!("compile {e:?}")),
        };
        match outcome {
            Ok(PolicyDecision::Deny {
                failed_precondition,
                ..
            }) => println!(
                "  {label}\n    rules={n} DENY msg={failed_precondition:?} (expect: {expect})"
            ),
            Ok(PolicyDecision::Grant) => {
                println!("  {label}\n    rules={n} GRANT (expect: {expect})  <-- MASKED")
            }
            Err(e) => println!("  {label}\n    rules={n} ERROR {e}"),
        };
    }
}

/// A rule that denies an edit iff some event with class=witness is in the history.
fn witness_rule(store: Arc<Store>, witness: i64) -> TracePolicy {
    let tail = Spec::Concat(vec![
        Spec::All,
        Spec::Test(
            vec![Atom {
                field: CLASS,
                cmp: Comparison::Eq,
                pat: Pat::Const(witness),
            }],
            true,
        ),
        Spec::All,
    ]);
    TracePolicy::new(
        store,
        [TraceRule::new(
            Rule::new(
                RuleMode::Forbid,
                Head::new([
                    (PRINCIPAL, Pattern::variable("p")),
                    (ACTION, Pattern::constant(act("edit"))),
                ]),
                to_expr(&tail),
            ),
            |_: &Record| ("D".into(), Vec::new()),
        )],
    )
    .unwrap()
}

fn cls(_store: &Arc<Store>, class: i64) -> Record {
    Record::new([
        (PRINCIPAL, Value::Int(0)),
        (ACTION, act("edit").into()),
        (CLASS, Value::Int(class)),
        (RESOURCE, Value::Int(0)),
    ])
}

fn denied(d: &PolicyDecision) -> bool {
    matches!(d, PolicyDecision::Deny { .. })
}

/// Cache-staleness and determinism invariants. The store cursor cache is process-wide,
/// keyed by (store, bindings), capacity 128, 2000 ms TTL.
fn inv() {
    let store = Arc::new(Store::new(4).unwrap());
    let mut history = History::new(Arc::clone(&store)).unwrap();
    for i in 0..50 {
        history.push(cls(&store, 1 + (i % 3))).unwrap();
    }
    let cand = cls(&store, 0);
    // V1 fresh-policy equivalence (compile determinism / hash-order independence).
    let mut v1 = 0;
    let mut base = None;
    for _ in 0..25 {
        let mut p = witness_rule(Arc::clone(&store), 7);
        let d = denied(&p.decide(&history, &cand).unwrap());
        if base.is_none() {
            base = Some(d);
        }
        if Some(d) != base {
            v1 += 1;
        }
    }
    // V2 repeat determinism on one policy.
    let mut mutp = witness_rule(Arc::clone(&store), 7);
    let mut v2 = 0;
    for _ in 0..400 {
        if denied(&mutp.decide(&history, &cand).unwrap()) != base.unwrap() {
            v2 += 1;
        }
    }
    // V3 irrelevant appends must not change the verdict (both grant-side and deny-side).
    let mut v3 = 0;
    for witness in [7i64, 1] {
        let s2 = Arc::new(Store::new(4).unwrap());
        let mut h2 = History::new(Arc::clone(&s2)).unwrap();
        for i in 0..200 {
            h2.push(cls(&s2, 1 + (i % 3))).unwrap();
        }
        if witness == 1 {
            h2.push(cls(&s2, 1)).unwrap();
        }
        let mut p = witness_rule(Arc::clone(&s2), witness);
        let before = denied(&p.decide(&h2, &cand).unwrap());
        for _i in 0..100 {
            h2.push(cls(&s2, 2)).unwrap();
        }
        let after = denied(&p.decide(&h2, &cand).unwrap());
        if before != after {
            v3 += 1;
            println!("    V3 FLIP witness={witness} before={before} after={after}");
        }
    }
    // V4 negative control: an append that DOES satisfy the test must flip the verdict.
    let s3 = Arc::new(Store::new(4).unwrap());
    let mut h3 = History::new(Arc::clone(&s3)).unwrap();
    for _ in 0..50 {
        h3.push(cls(&s3, 1)).unwrap();
    }
    let mut p3 = witness_rule(Arc::clone(&s3), 7);
    let before = denied(&p3.decide(&h3, &cand).unwrap());
    h3.push(cls(&s3, 7)).unwrap();
    let after = denied(&p3.decide(&h3, &cand).unwrap());
    let v4 = if before == false && after { 0 } else { 1 };
    // V5 TTL crossing: warm decide, wait past the 2000 ms TTL, decide again.
    let mut p5 = witness_rule(Arc::clone(&store), 7);
    let t0 = std::time::Instant::now();
    let warm = denied(&p5.decide(&history, &cand).unwrap());
    let warm_ns = t0.elapsed().as_nanos();
    std::thread::sleep(std::time::Duration::from_millis(2_100));
    let t1 = std::time::Instant::now();
    let cold = denied(&p5.decide(&history, &cand).unwrap());
    let cold_ns = t1.elapsed().as_nanos();
    let v5 = if warm == cold { 0 } else { 1 };
    // V6 eviction pressure: 300 other stores exceed the 128-entry cursor cache.
    for s in 0..300 {
        let sx = Arc::new(Store::new(4).unwrap());
        let mut hx = History::new(Arc::clone(&sx)).unwrap();
        hx.push(cls(&sx, 1)).unwrap();
        let mut px = witness_rule(Arc::clone(&sx), 7);
        let _ = px.decide(&hx, &cls(&sx, 0));
        if s % 50 == 0 {
            let _ = s;
        }
    }
    let mut p6 = witness_rule(Arc::clone(&store), 7);
    let evicted = denied(&p6.decide(&history, &cand).unwrap());
    let v6 = if evicted == base.unwrap() { 0 } else { 1 };
    println!(
        "invariants: V1_fresh_policy={v1} V2_repeat={v2} V3_irrelevant_append={v3} V4_control_flipped={}/1 V5_ttl_cross={v5} (warm {} ns -> cold {} ns) V6_eviction={v6}",
        if v4 == 0 { 1 } else { 0 },
        warm_ns,
        cold_ns,
    );
    if v1 + v2 + v3 + v5 + v6 + v4 > 0 {
        println!("INVARIANT VIOLATION PRESENT");
    }
}

/// Duplicate field names inside one record: is the input ambiguity resolved silently?
fn dup() {
    let dup_rec = |a: i64, b: i64| {
        Record::new([
            (PRINCIPAL, Value::Int(0)),
            (ACTION, act("edit").into()),
            (CLASS, Value::Int(a)),
            (CLASS, Value::Int(b)),
            (RESOURCE, Value::Int(0)),
        ])
    };
    for (a, b) in [(0i64, 1i64), (1, 0)] {
        let store = Arc::new(Store::new(4).unwrap());
        let mut history = History::new(Arc::clone(&store)).unwrap();
        let pushed = history.push(dup_rec(a, b));
        let mut p = witness_rule(Arc::clone(&store), a);
        let mut q = witness_rule(Arc::clone(&store), b);
        let engine_a = p.decide(&history, &dup_rec(a, b));
        let engine_b = q.decide(&history, &dup_rec(a, b));
        println!(
            "  record has {CLASS}={a} AND {CLASS}={b}: push={:?} | rule(class={a})={:?} | rule(class={b})={:?}",
            pushed.map(|_| "accepted").map_err(|e| format!("{e:?}")),
            engine_a.map(|d| if denied(&d) { "Deny".to_string() } else { "Grant".to_string() }).unwrap_or_else(|e| format!("{e:?}")),
            engine_b.map(|d| if denied(&d) { "Deny".to_string() } else { "Grant".to_string() }).unwrap_or_else(|e| format!("{e:?}")),
        );
    }
}

/// Field-omission: can a candidate that leaves out a field evade a rule that would deny it?
fn evade() {
    let shapes: Vec<(&str, Vec<(&'static str, Pat)>, Spec, &str)> = vec![
        (
            "head constant on class=0, tail=All",
            vec![(CLASS, Pat::Const(0)), (ACTION, Pat::Act("edit"))],
            Spec::All,
            "denies every edit whose class is 0",
        ),
        (
            "head variable class=c, tail=class=0",
            vec![(CLASS, Pat::Var("c".into())), (ACTION, Pat::Act("edit"))],
            Spec::Test(
                vec![Atom {
                    field: CLASS,
                    cmp: Comparison::Eq,
                    pat: Pat::Const(0),
                }],
                true,
            ),
            "denies when the history has a class=0 event",
        ),
        (
            "head variable principal=p, tail=class=0",
            vec![
                (PRINCIPAL, Pat::Var("p".into())),
                (ACTION, Pat::Act("edit")),
            ],
            Spec::Test(
                vec![Atom {
                    field: CLASS,
                    cmp: Comparison::Eq,
                    pat: Pat::Const(0),
                }],
                true,
            ),
            "denies every edit when history has class=0",
        ),
    ];
    let variants: Vec<(&str, Ev)> = vec![
        (
            "full record",
            Ev {
                principal: Some(0),
                action: Some("edit".into()),
                class: Some(0),
                label: None,
                resource: Some(0),
            },
        ),
        (
            "CLASS omitted",
            Ev {
                principal: Some(0),
                action: Some("edit".into()),
                class: None,
                label: None,
                resource: Some(0),
            },
        ),
        (
            "PRINCIPAL omitted",
            Ev {
                principal: None,
                action: Some("edit".into()),
                class: Some(0),
                label: None,
                resource: Some(0),
            },
        ),
    ];
    for (label, head, tail, _doc) in &shapes {
        for (vlabel, cand) in &variants {
            let (engine, enote) =
                engine_verdict(RuleMode::Forbid, head, tail, &small_histories()[1], cand);
            let (wrap, _) =
                wrapper_verdict(RuleMode::Forbid, head, tail, &small_histories()[1], cand);
            println!(
                "  {label:<44} | {vlabel:<17} engine={:<5} wrapper={:<5} {}{}",
                if engine { "Deny" } else { "Grant" },
                if wrap { "Deny" } else { "Grant" },
                if engine != wrap { "DIVERGENT" } else { "" },
                if enote.contains("rejected") || enote.contains("ERROR") {
                    format!("<< {enote}")
                } else {
                    String::new()
                },
            );
        }
    }
}

/// Audit mode is documented as "reports would-be denials but appends them as granted
/// events". Does an append failure (T9 arena exhaustion) convert report-only into enforced?
fn auditx(big: usize, rounds: usize) {
    let store = Arc::new(Store::new(4).unwrap());
    let mut history = History::new(Arc::clone(&store)).unwrap();
    // A rule that denies nothing here, so any denial reported must come from an append failure.
    let rule = TraceRule::new(
        Rule::new(
            RuleMode::Forbid,
            Head::new([
                (PRINCIPAL, Pattern::variable("p")),
                (ACTION, Pattern::constant(act("edit"))),
            ]),
            to_expr(&Spec::Test(
                vec![Atom {
                    field: CLASS,
                    cmp: Comparison::Eq,
                    pat: Pat::Const(999),
                }],
                true,
            )),
        ),
        |_: &Record| ("D".into(), Vec::new()),
    );
    let policy = RulePolicy::new().rule(RuleSet::new(vec![rule])).audit();
    let mut enforced = 0;
    let mut reported = 0;
    let mut first = String::new();
    for i in 0..rounds {
        let batch = [Record::new([
            (PRINCIPAL, Value::Int(0)),
            (ACTION, act("edit").into()),
            (CLASS, Value::Int(0)),
            (LABEL, Value::Str(format!("v{i}-{}", "z".repeat(big)))),
        ])];
        let mut observed = Vec::new();
        let outcome = policy.check(&mut history, &batch, |_, d| {
            observed.push(d.clone_decided())
        });
        for d in &observed {
            if *d == Decided::Deny {
                reported += 1;
            }
        }
        if let Err(denials) = outcome {
            enforced += denials.len();
            if first.is_empty() {
                first = denials[0].failed_precondition.clone();
            }
        }
    }
    println!("  big={big:>5} rounds={rounds:>6} audit_reported_denials={reported:>6} enforced_denials_returned={enforced:>6} first={first:?}");
}

fn main() {
    let a: Vec<String> = std::env::args().collect();
    let cmd = a.get(1).map(String::as_str).unwrap_or("exh");
    if cmd == "auditx" {
        auditx(
            a.get(2).and_then(|v| v.parse().ok()).unwrap_or(4096),
            a.get(3).and_then(|v| v.parse().ok()).unwrap_or(600),
        );
        return;
    }
    for (name, f) in [
        ("inv", inv as fn()),
        ("dup", dup as fn()),
        ("evade", evade as fn()),
    ] {
        if cmd == name {
            f();
            return;
        }
    }
    if cmd == "multi" {
        multirule();
        return;
    }
    if cmd == "edge" {
        edge();
        return;
    }
    let depth: usize = a.get(2).and_then(|v| v.parse().ok()).unwrap_or(2);
    let size: usize = a.get(3).and_then(|v| v.parse().ok()).unwrap_or(7);
    let long = a.get(4).map(String::as_str) == Some("long");
    let mut checked = 0usize;
    let mut mismatches = 0usize;
    let mut skipped = 0usize;
    let mut reasons: std::collections::BTreeMap<String, usize> = std::collections::BTreeMap::new();
    let mut classify = |note: &str| {
        let after = note.split(": ").nth(1).unwrap_or("other");
        let key = after
            .split(['{', '('])
            .next()
            .unwrap_or("other")
            .trim()
            .to_string();
        *reasons.entry(key).or_default() += 1;
    };
    let mut shown = 0usize;
    let mut glue = 0usize;
    let compare_wrapper = a.iter().any(|v| v == "wrap");
    for tail in build_specs(depth, size) {
        for head in heads() {
            for mode in [RuleMode::Forbid, RuleMode::Require] {
                for events in if long {
                    big_histories()
                } else {
                    small_histories()
                } {
                    for cand in candidates() {
                        let expected = match oracle_verdict(mode, &head, &tail, &events, &cand) {
                            Ok(v) => v,
                            Err(_) => {
                                skipped += 1;
                                continue;
                            }
                        };
                        let (got, note) = engine_verdict(mode, &head, &tail, &events, &cand);
                        let (wrap, wnote) = if compare_wrapper {
                            wrapper_verdict(mode, &head, &tail, &events, &cand)
                        } else {
                            (got, String::new())
                        };
                        checked += 1;
                        if note.contains("rejected") || note.contains("ERROR") {
                            skipped += 1;
                            classify(&note);
                            continue;
                        }
                        if compare_wrapper && wrap != got {
                            glue += 1;
                            if shown < 25 && cmd != "quiet" {
                                println!("GLUE DIVERGENCE engine={note} wrapper={wnote}\n  spec={tail:?}\n  head={head:?}\n  events={events:?}\n  cand={cand:?}", );
                                shown += 1;
                            }
                        }
                        if got != expected {
                            mismatches += 1;
                            if shown < 25 && cmd != "quiet" {
                                println!("MISMATCH mode={mode:?} expect={}\n  spec={tail:?}\n  head={head:?}\n  events={events:?}\n  cand={cand:?}\n  {note}", if expected { "Deny" } else { "Grant" });
                                shown += 1;
                            }
                        }
                    }
                }
            }
        }
        if a.get(2).map(String::as_str) == Some("once") {
            break;
        }
    }
    println!(
        "differential: checked={checked} mismatches={mismatches} wrapper_divergences={glue} skipped(fixture/limits)={skipped}"
    );
    for (k, v) in &reasons {
        println!("    skip {k}: {v}");
    }
    if mismatches > 0 && cmd != "quiet" {
        println!("SEMANTIC DIVERGENCE PRESENT");
    }
}
