// Copyright (c) Microsoft Corporation.
// Licensed under the MIT License.

//! Gate G44: **the guard interpreter is a flat, per-kind program decided at load** (
//! the last named term of the eager commit pass).
//!
//! Why this gate exists. and G42 priced the shipping eager
//! commit pass by components and named what was left: routing 4 ns, **guard evaluation 12–15 ns
//! per evaluation** (two evaluations per committed event at the binding-churn shape), carrier
//! fold 12–14 ns. The guard term was a tree walk: one `Box` chase per connective, one `match`
//! per operand to find out which kind of operand it was, and an `Option<bool>` carried up
//! through every node — all of it re-derived per committed event from facts the load already
//! had.
//!
//!  replaces it with the route-flattening discipline (gate G32 is the template): one
//! **flat, jump-threaded program per event kind**, built by `guard::compile`, whose atoms name
//! pre-resolved operand slots and whose short circuit is encoded in jump targets. `Not` is not
//! an instruction — it is a swap of two targets, which is De Morgan applied to control flow,
//! and legal here for the same reason per-event `!` is a real node at all: `compile` enforces
//! the resolvability side condition, so `Ne` is the classical negation of `Eq`
//!
//!
//! The hard assertions, all deterministic (the nanoseconds live in the wall-clock runner
//! `tools/g42-run.sh`) because the ns arms of gates G41 and G42 went red un-pinned at
//! `loadavg` ~15.
//!
//! 1. **the program decides exactly what the tree decided.** A spec interpreter over
//!    **author** `GuardNode` — the form the author wrote, before any flattening — is run
//!    against `CompiledGuard::eval_keyed` over a matrix of guards × kinds × assignments
//!    every comparison operator, every sort, `key.<field>` operands, `Not` at the root, under
//!    `And`/`Or`, and double-negated. 0 disagreements, and the loud paths (`None`) agree too
//!    a `key.<field>` atom outside a keyed commit is `None` in both, never `false`.
//! 2. **the program is flat and small.** Instruction count is exactly `2 + atoms` (two answer
//!    slots, one instruction per atom — the connectives cost nothing because they became
//!    targets), and the entry instruction is an atom, not a dispatch node.
//! 3. **the program table is predicted, measured and capped.** `program_reserve_bytes ==
//!    bytes_held`, printed as **raw bytes** (the lesson: a ratio of 1.000 can be
//!    rounding-lucky, a byte triple cannot), and a `max_guard_program_bytes` below the holding
//!    refuses the policy with `RefusalKind::GuardProgramBytes` naming both numbers, rather than
//!    keeping a fatter interpreter than the policy declared room for.
//! 4. **the short circuit is a load fact, and it is counted.** `Report::guard_atoms_evaluated`
//!    counts the atoms the programs actually read: an `Or` whose first atom holds charges 1,
//!    the same guard with the first atom failing charges 2, and the churn pass charges exactly
//!    the atoms its two guards can reach — no hidden per-atom dispatch, and no atom that
//!    load decided was irrelevant is ever read.
//! 5. **per-kind resolution survives the flattening.** Two kinds that declare the same field
//!    names in different orders get programs whose atom operand slots differ, and both
//!    evaluate correctly.
//! 6. **no verdict and no witness position moved**, across
//!    `KeyMaterialization::{Lazy, OnCommit} x BuildDirection::{SpanBounded, FullForward}`, on
//!    the generated corpora (keyed) and on the churn rule itself: 0 divergences.

use std::time::Instant;

use jtl0::admit::{load, BuildDirection, Caps, KeyMaterialization, RefusalKind};
use jtl0::guard::{
    self, CmpOp, FlatOperand, Guard, GuardNode, Instr, Operand, COperand, CGuardNode,
};
use jtl0::gen;
use jtl0::parse::parse_policy;
use jtl0::partition::KeyCtx;
use jtl0::report::Report;
use jtl0::value::{Event, EventKind, Schema, Sort, TextIntern, Value};

const SEED: u64 = 0x2026_1125_5_EED;

/// The schema every equivalence arm runs on: two kinds declaring the **same names
/// different orders** (the proof, now pointed at the program), covering every sort a guard
/// may compare.
fn matrix_schema() -> (Schema, TextIntern) {
    let mut s = Schema::new();
    let mut intern = TextIntern::new();
    let _ = intern.intern("alpha"); // panic-ok: fixture
    let _ = intern.intern("beta"); // panic-ok: fixture
    s.add_kind(
        "k_first",
        &[
            ("i", Sort::Int),
            ("d", Sort::Decimal),
            ("b", Sort::Bool),
            ("t", Sort::Text),
            ("p", Sort::Int),
            ("q", Sort::Int),
        ],
    )
    .expect("kind fits"); // panic-ok: fixture
    s.add_kind(
        "k_second",
        &[
            ("q", Sort::Int),
            ("p", Sort::Int),
            ("t", Sort::Text),
            ("b", Sort::Bool),
            ("d", Sort::Decimal),
            ("i", Sort::Int),
        ],
    )
    .expect("kind fits"); // panic-ok: fixture
    (s, intern)
}

fn f(name: &str) -> Operand {
    Operand::Field(name.to_string())
}
fn kf(name: &str) -> Operand {
    Operand::KeyField(name.to_string())
}
fn lit(v: Value) -> Operand {
    Operand::Lit(v)
}
fn cmp(lhs: Operand, op: CmpOp, rhs: Operand) -> GuardNode {
    GuardNode::Atom(guard::Atom { lhs, op, rhs })
}
fn and(a: GuardNode, b: GuardNode) -> GuardNode {
    GuardNode::And(Box::new(a), Box::new(b))
}
fn or(a: GuardNode, b: GuardNode) -> GuardNode {
    GuardNode::Or(Box::new(a), Box::new(b))
}
fn not(a: GuardNode) -> GuardNode {
    GuardNode::Not(Box::new(a))
}

/// The **spec**: the author tree, interpreted the obvious way. Names are resolved here, at
/// read time, exactly as the author wrote them — this is the authority the flat program is
/// graded against, and it shares no code with the compiler.
fn spec(
    node: &GuardNode,
    kind: &EventKind,
    ev: &Event,
    key_names: &[&str],
    key_vals: &[Value],
) -> Option<bool> {
    match node {
        GuardNode::True => Some(true),
        GuardNode::False => Some(false),
        GuardNode::And(a, b) => Some(spec(a, kind, ev, key_names, key_vals)? && spec(b, kind, ev, key_names, key_vals)?),
        GuardNode::Or(a, b) => Some(spec(a, kind, ev, key_names, key_vals)? || spec(b, kind, ev, key_names, key_vals)?),
        GuardNode::Not(a) => Some(!spec(a, kind, ev, key_names, key_vals)?),
        GuardNode::Atom(at) => {
            let l = spec_val(&at.lhs, kind, ev, key_names, key_vals)?;
            let r = spec_val(&at.rhs, kind, ev, key_names, key_vals)?;
            Some(guard::apply_cmp(&l, at.op, &r))
        }
    }
}

fn spec_val(
    op: &Operand,
    kind: &EventKind,
    ev: &Event,
    key_names: &[&str],
    key_vals: &[Value],
) -> Option<Value> {
    match op {
        Operand::Lit(v) => Some(v.clone()),
        Operand::Field(n) => kind.field_index(n).and_then(|i| ev.fields.get(i)).cloned(),
        Operand::KeyField(n) => key_names
            .iter()
            .position(|k| *k == n)
            .and_then(|slot| key_vals.get(slot))
            .cloned(),
    }
}

/// The guard bodies the equivalence arm runs: every operator, every sort, key references,
/// negation in every position, and the two bodies the binding-churn fixture uses.
fn matrix_guards(intern: &mut TextIntern) -> Vec<(&'static str, Guard)> {
    let sym_alpha = intern.intern("alpha").expect("interns"); // panic-ok: fixture
    [
        ("i == 7", cmp(f("i"), CmpOp::Eq, lit(Value::Int(7)))),
        ("i != 7", cmp(f("i"), CmpOp::Ne, lit(Value::Int(7)))),
        ("d > d (false by trichotomy)", cmp(f("d"), CmpOp::Gt, f("d"))),
        ("i >= p && i <= p", and(cmp(f("i"), CmpOp::Ge, f("p")), cmp(f("i"), CmpOp::Le, f("p")))),
        ("d <= 3500", cmp(f("d"), CmpOp::Le, lit(Value::Decimal(3500)))),
        ("d > 3500", cmp(f("d"), CmpOp::Gt, lit(Value::Decimal(3500)))),
        ("b == true", cmp(f("b"), CmpOp::Eq, lit(Value::Bool(true)))),
        ("t == alpha", cmp(f("t"), CmpOp::Eq, lit(Value::Text(sym_alpha)))),
        ("i == p", cmp(f("i"), CmpOp::Eq, f("p"))),
        ("key.p == p", cmp(kf("p"), CmpOp::Eq, f("p"))),
        (
            "key.p == p && key.q == q",
            and(cmp(kf("p"), CmpOp::Eq, f("p")), cmp(kf("q"), CmpOp::Eq, f("q"))),
        ),
        (
            "!(key.p == p && (key.q == q || i == 0))",
            not(and(
                cmp(kf("p"), CmpOp::Eq, f("p")),
                or(cmp(kf("q"), CmpOp::Eq, f("q")), cmp(f("i"), CmpOp::Eq, lit(Value::Int(0)))),
            )),
        ),
        (
            "i >= 2 && i <= 4 || b",
            or(and(cmp(f("i"), CmpOp::Ge, lit(Value::Int(2))), cmp(f("i"), CmpOp::Le, lit(Value::Int(4)))), f_bool()),
        ),
        ("!!(i != 3)", not(not(cmp(f("i"), CmpOp::Ne, lit(Value::Int(3)))))),
        (
            "t != alpha || i < 100",
            or(cmp(f("t"), CmpOp::Ne, lit(Value::Text(sym_alpha))), cmp(f("i"), CmpOp::Lt, lit(Value::Int(100)))),
        ),
        (
            "not_edit (churn)",
            not(and(
                cmp(f("p"), CmpOp::Eq, kf("p")),
                and(cmp(f("q"), CmpOp::Eq, kf("q")), cmp(f("i"), CmpOp::Eq, lit(Value::Int(1)))),
            )),
        ),
        (
            "same_read (churn)",
            and(
                cmp(f("p"), CmpOp::Eq, kf("p")),
                and(cmp(f("q"), CmpOp::Eq, kf("q")), cmp(f("i"), CmpOp::Eq, lit(Value::Int(0)))),
            ),
        ),
        ("true", GuardNode::True),
        ("false", GuardNode::False),
        ("!true", not(GuardNode::True)),
        ("!(false && i == 1)", not(and(GuardNode::False, cmp(f("i"), CmpOp::Eq, lit(Value::Int(1)))))),
    ]
    .into_iter()
    .map(|(name, root)| (name, Guard::new(0, name, root)))
    .collect()
}

fn f_bool() -> GuardNode {
    cmp(f("b"), CmpOp::Eq, lit(Value::Bool(false)))
}

/// One assignment for the matrix: `(i, d, b, t, p, q)` in `k_first`'s declared order, plus
/// key coordinates `(p, q)`.
fn assignments() -> Vec<(i64, i64, bool, &'static str, i64, i64, (i64, i64))> {
    vec![
        (7, 3500, true, "alpha", 1, 2, (1, 2)),
        (7, 3500, true, "alpha", 1, 3, (1, 2)),
        (0, 3500, false, "beta", 0, 0, (0, 0)),
        (3, 3501, false, "beta", 5, 5, (5, 5)),
        (2, 3499, true, "alpha", 5, 6, (6, 5)),
        (100, 0, true, "beta", 0, 1, (0, 1)),
        (1, 1, false, "alpha", 1, 1, (1, 1)),
    ]
}

#[test]
fn flat_program_agrees_with_the_author_tree_on_every_sort_kind_and_shape() {
    let (schema, intern) = matrix_schema();
    let kinds: Vec<&EventKind> = vec![
        schema.kind(0).expect("kind"), // panic-ok: fixture
        schema.kind(1).expect("kind"), // panic-ok: fixture
    ];
    let mut checked = 0usize;
    let mut disagree: Vec<String> = Vec::new();
    let mut intern = intern;
    for (name, g) in matrix_guards(&mut intern) {
        let cg = guard::compile(&g, &schema).unwrap_or_else(|e| panic!("{name}: compiles: {e}"));
        for kind in kinds.iter() {
            for (i, d, b, t, p, q, (kp, kq)) in assignments() {
                // The values in **this kind's** declared order, so a shared-index shortcut
                // would be caught here rather than in a benchmark.
                let mut fields: Vec<Value> = Vec::new();
                for fd in kind.fields.iter() {
                    let v = match fd.name.as_str() {
                        "i" => Value::Int(i),
                        "d" => Value::Decimal(d),
                        "b" => Value::Bool(b),
                        "t" => Value::Text(intern.intern(t).expect("interns")), // panic-ok: fixture
                        "p" => Value::Int(p),
                        "q" => Value::Int(q),
                        other => panic!("unexpected field {other}"), // panic-ok: fixture
                    };
                    fields.push(v);
                }
                let ev = Event::new(kind.id, fields);
                let key_names = ["p", "q"];
                let key_vals = vec![Value::Int(kp), Value::Int(kq)];
                // `coord_of_field` is what a rule's KindPlan provides at commit: field index
                // (in this kind) -> coordinate slot.
                let mut coord_of_field = vec![jtl0::partition::NO_COORD; kind.fields.len()];
                for (slot, kn) in key_names.iter().enumerate() {
                    coord_of_field[kind.field_index(kn).expect("field")] = slot as u8; // panic-ok: fixture
                }
                let ctx = KeyCtx { coord_of_field: &coord_of_field, values: &key_vals };
                let want = spec(&g.root, kind, &ev, &key_names, &key_vals);
                let got = cg.eval_keyed(ev.borrowed(), Some(&ctx));
                checked += 1;
                if want != got {
                    disagree.push(format!("{name}/kind{}: spec {want:?} program {got:?}", kind.id));
                }
                // A `key.<field>` atom with no key in scope is `None` in both readings, never
                // a silent `false` — the L4 bug class this module exists to prevent.
                let want_naked = spec(&g.root, kind, &ev, &[], &[]);
                let got_naked = cg.eval(ev.borrowed());
                checked += 1;
                if want_naked != got_naked {
                    disagree.push(format!("{name}/kind{} (no key): spec {want_naked:?} program {got_naked:?}", kind.id));
                }
            }
        }
    }
    println!("G44 tag=equivalence pairs={checked} disagreements={}", disagree.len());
    assert!(disagree.is_empty(), "the flat program disagrees with the author tree: {disagree:?}");
    assert!(checked >= 400, "the equivalence matrix compared only {checked} evaluations");
}

#[test]
fn program_is_flat_predicted_bounded_and_refuses_a_cap_it_cannot_meet() {
    let (schema, intern) = matrix_schema();
    let mut intern = intern;
    let churn = matrix_guards(&mut intern)
        .into_iter()
        .find(|(name, _)| *name == "not_edit (churn)")
        .expect("churn guard"); // panic-ok: fixture
    let cg = guard::compile(&churn.1, &schema).expect("compiles"); // panic-ok: fixture

    // (2) flat: two answer slots plus one instruction per atom. The connectives cost nothing,
    // because a connective became a jump target rather than an instruction.
    let atoms = guard::count_atoms(&churn.1.root);
    assert_eq!(cg.atoms, atoms, "the compiled guard reports its atom count");
    let p = &cg.per_kind[0];
    assert_eq!(p.len_instrs(), 2 + atoms, "a program of {atoms} atoms holds {} instructions, not 2 + {atoms}", p.len_instrs());
    assert_eq!(p.len_atoms(), atoms);
    assert_eq!(p.len_lits(), count_lit_operands(&churn.1.root), "the literal table holds the body's literal operands");
    assert!(matches!(p.instr_at(p.entry()), Some(Instr::Atom { .. })), "the entry instruction is an atom, not a dispatch node");
    let mut done_slots = 0;
    for pc in 0..p.len_instrs() {
        match p.instr_at(pc) {
            Some(Instr::Done { .. }) => done_slots += 1,
            Some(Instr::Atom { lhs, rhs, .. }) => {
                // An inline atom's operands must address slots that exist: a field index below
                // the kind's arity, a literal index inside the literal table.
                let arity = jtl0::value::MAX_FIELDS_PER_KIND;
                for op in [lhs, rhs] {
                    match op {
                        FlatOperand::Field(i) | FlatOperand::KeyField(i) => assert!((i as usize) < arity, "a field slot escapes the kind"),
                        FlatOperand::Lit(i) => assert!((i as usize) < p.len_lits(), "a literal slot escapes the literal table"),
                    }
                }
            }
            None => panic!("instruction hole at {pc}"), // panic-ok: fixture
        }
    }
    assert_eq!(done_slots, 2, "exactly two answer slots, one per verdict");

    // (3) predicted == held, in bytes. The author-side arithmetic first: what the load may
    // predict from the declared body alone.
    let lits = count_lit_operands(&churn.1.root);
    let per_kind = guard::program_reserve_bytes(atoms, lits);
    let predicted = cg.per_kind.len() * per_kind;
    println!(
        "G44 tag=program_bytes kinds={} atoms={} lits={} per_program_predicted={} per_program_held={} \
         predicted={} held={} ratio={:.3} size_instr={} size_atom={} size_value={}",
        cg.per_kind.len(),
        atoms,
        lits,
        per_kind,
        p.bytes_held(),
        predicted,
        cg.bytes_held(),
        cg.bytes_held() as f64 / predicted as f64,
        std::mem::size_of::<Instr>(),
        std::mem::size_of::<guard::FlatAtom>(),
        std::mem::size_of::<Value>(),
    );
    assert_eq!(cg.program_reserve_bytes, predicted, "the guard's own prediction is not the author arithmetic");
    assert_eq!(cg.bytes_held(), predicted, "the program table holds {} B against the {predicted} B predicted", cg.bytes_held());
    assert_eq!(p.bytes_held(), per_kind, "one program holds {} B against the {per_kind} B predicted", p.bytes_held());

    // (5) per-kind resolution survives: the same body, two kinds that order their fields
    // differently, must produce different atom slots and correct answers.
    let other = &cg.per_kind[1];
    // The atoms live inline in the instructions, so the gate walks the instruction array.
    let atoms_of = |prog: &jtl0::guard::GuardProgram| -> Vec<guard::FlatAtom> {
        (0..prog.len_instrs()).filter_map(|pc| prog.atom_at(pc)).collect()
    };
    let first_field_of_p = |prog: &jtl0::guard::GuardProgram| -> Vec<u16> {
        atoms_of(prog)
            .iter()
            .filter_map(|a| match a.lhs {
                FlatOperand::Field(i) => Some(i),
                _ => None,
            })
            .collect()
    };
    let a_slots = first_field_of_p(p);
    let b_slots = first_field_of_p(other);
    assert_ne!(a_slots, b_slots, "both kinds resolved the same field indices: {a_slots:?} vs {b_slots:?}");
    // The program for kind 1 resolves `i` to its own slot, and `key.p` stays a **field** index
    // in that kind (the coordinate mapping is the rule's business, shared by every rule).
    let keyfield_slots: Vec<u16> = atoms_of(other)
        .iter()
        .flat_map(|a| [a.lhs, a.rhs])
        .filter_map(|o| match o {
            FlatOperand::KeyField(i) => Some(i),
            _ => None,
        })
        .collect();
    assert!(!keyfield_slots.is_empty(), "the body's key.<field> atoms vanished in the flatten");
    let kinds_schema = jtl0::guard::compile_tree(&churn.1, &schema).expect("tree form");
    assert_eq!(kinds_schema.len(), 2, "one tree body per declared kind");
    let mut want_slots = Vec::new();
    tree_key_slots(&kinds_schema[1], &mut want_slots);
    want_slots.sort_unstable();
    let mut got_slots = keyfield_slots.clone();
    got_slots.sort_unstable();
    println!("G44 tag=key_slots kind=1 tree_slots={want_slots:?} program_slots={got_slots:?}");
    assert_eq!(got_slots, want_slots, "the program's key.<field> slots are not the tree's field indices for this kind");
    assert!(!got_slots.is_empty(), "the tree body has no key reference to compare");

    // (3b) the cap. A declared ceiling below the holding refuses the policy and names both
    // numbers; it never keeps a fatter interpreter than the policy declared room for.
    let src = "event e(p: int, q: int, i: int)\nguard g { p == key.p && q == key.q && i == 1 }\nrequire r on e partition by p, q horizon 8 g ;\n";
    let mut intern2 = TextIntern::new();
    let parsed = parse_policy(src, &mut intern2).expect("parses"); // panic-ok: fixture
    let out = load(
        &parsed.policy,
        &Caps { max_guard_program_bytes: 1, ..Caps::default() },
        16,
    );
    let refused = out
        .refusals
        .iter()
        .any(|r| r.kind == RefusalKind::GuardProgramBytes && r.measured.contains("guard_program_bytes="));
    println!(
        "G44 tag=cap_refusal held={} reserve={} cap={} refused={} rules_loaded={}",
        out.report.guard_program_bytes_held,
        out.report.guard_program_reserve_bytes,
        out.report.max_guard_program_bytes,
        refused,
        out.accepted(),
    );
    assert!(refused, "a 1 B ceiling on the guard programs did not refuse with GuardProgramBytes: {:?}", out.refusals.iter().map(|r| r.kind).collect::<Vec<_>>());
    // The same shape as the other policy-wide table caps (`TooManyKinds`, G26's intern caps)
    // the *policy* is refused, and a caller that ignores `accepted()` is the caller's bug
    // loader does not quietly keep the over-cap table behind a green answer.
    assert!(!out.accepted(), "a 1 B guard-program ceiling left the policy accepted");
    assert!(out.report.guard_program_bytes_held > 0, "the held number was not published");
    // The same policy at the default cap loads, and the pair is equal there too.
    let ok = load(&parsed.policy, &Caps::default(), 16);
    assert_eq!((ok.loaded.rules.len(), ok.refusals.len()), (1, 0)); // panic-ok: fixture
    assert_eq!(
        ok.report.guard_program_bytes_held, ok.report.guard_program_reserve_bytes,
        "predicted {} != held {} at the default cap",
        ok.report.guard_program_reserve_bytes, ok.report.guard_program_bytes_held
    );
    println!(
        "G44 tag=cap_ok held={} predicted={} cap={} ratio=1.000",
        ok.report.guard_program_bytes_held,
        ok.report.guard_program_reserve_bytes,
        ok.report.max_guard_program_bytes,
    );
}

/// Every `key.<field>` operand a compiled tree body holds, as the field index the tree
/// resolved **for this kind**. The program's KeyField slots must be exactly this multiset.
fn tree_key_slots(node: &CGuardNode, out: &mut Vec<u16>) {
    match node {
        CGuardNode::True | CGuardNode::False => {}
        CGuardNode::Atom(a) => {
            for op in [&a.lhs, &a.rhs] {
                if let COperand::KeyField(i) = op {
                    out.push(*i as u16);
                }
            }
        }
        CGuardNode::And(a, b) | CGuardNode::Or(a, b) => {
            tree_key_slots(a, out);
            tree_key_slots(b, out);
        }
        CGuardNode::Not(a) => tree_key_slots(a, out),
    }
}

fn count_lit_operands(node: &GuardNode) -> usize {
    match node {
        GuardNode::True | GuardNode::False => 0,
        GuardNode::Atom(a) => {
            usize::from(matches!(a.lhs, Operand::Lit(_))) + usize::from(matches!(a.rhs, Operand::Lit(_)))
        }
        GuardNode::And(a, b) | GuardNode::Or(a, b) => count_lit_operands(a) + count_lit_operands(b),
        GuardNode::Not(a) => count_lit_operands(a),
    }
}

#[test]
fn short_circuit_is_decided_at_load_and_counted_per_atom() {
    let mut schema = Schema::new();
    schema.add_kind("k", &[("n", Sort::Int), ("m", Sort::Int)]).expect("kind"); // panic-ok: fixture
    let kind = schema.kind(0).expect("kind"); // panic-ok: fixture

    let g_or = Guard::new(
        0,
        "or_body",
        or(cmp(f("n"), CmpOp::Eq, lit(Value::Int(1))), cmp(f("m"), CmpOp::Eq, lit(Value::Int(2)))),
    );
    let cg = guard::compile(&g_or, &schema).expect("compiles"); // panic-ok: fixture
    // The load put the first atom at the entry, with `t` pointing straight at the true answer.
    let p = &cg.per_kind[0];
    match p.instr_at(p.entry()) {
        Some(Instr::Atom { t, .. }) => assert_eq!(
            p.instr_at(t as usize),
            Some(Instr::Done { value: true }),
            "an Or whose first atom holds must jump to the answer, not walk on"
        ),
        other => panic!("entry is not an atom: {other:?}"), // panic-ok: fixture
    }

    let mut rep = Report::new();
    let ev_true = Event::new(0, vec![Value::Int(1), Value::Int(9)]);
    // Both atoms false: the Or must fall through to the second one.
    let ev_false = Event::new(0, vec![Value::Int(0), Value::Int(9)]);
    assert!(cg.eval_keyed_charged(ev_true.borrowed(), None, &mut rep) == Some(true)); // panic-ok: fixture
    assert_eq!(rep.guard_atoms_evaluated, 1, "the Or short-circuited at the load's first atom: {} atoms read", rep.guard_atoms_evaluated);
    assert!(cg.eval_keyed_charged(ev_false.borrowed(), None, &mut rep) == Some(false)); // panic-ok: fixture
    assert_eq!(rep.guard_atoms_evaluated, 3, "the failing first atom must fall through to the second ({} total)", rep.guard_atoms_evaluated);

    // And-chain: the second atom is only read when the first holds.
    let g_and = Guard::new(
        0,
        "and_body",
        and(cmp(f("n"), CmpOp::Eq, lit(Value::Int(1))), cmp(f("m"), CmpOp::Eq, lit(Value::Int(2)))),
    );
    let cg2 = guard::compile(&g_and, &schema).expect("compiles"); // panic-ok: fixture
    let mut rep2 = Report::new();
    assert_eq!(cg2.eval_keyed_charged(jtl0::value::EventRef::of(&Event::new(0, vec![Value::Int(0), Value::Int(2)])), None, &mut rep2), Some(false));
    assert_eq!(rep2.guard_atoms_evaluated, 1, "a failing first atom of an And must not read the second");
    assert_eq!(cg2.eval_keyed_charged(jtl0::value::EventRef::of(&Event::new(0, vec![Value::Int(1), Value::Int(9)])), None, &mut rep2), Some(false));
    assert_eq!(rep2.guard_atoms_evaluated, 3, "the second atom is read exactly when the first holds");

    // Negation costs nothing: `!(n == 1)` runs one atom and swaps targets.
    let g_not = Guard::new(0, "not_body", not(cmp(f("n"), CmpOp::Eq, lit(Value::Int(1)))));
    let cg3 = guard::compile(&g_not, &schema).expect("compiles"); // panic-ok: fixture
    let p3 = &cg3.per_kind[0];
    assert_eq!(p3.len_instrs(), 3, "one atom, two answers");
    match p3.instr_at(p3.entry()) {
        Some(Instr::Atom { t, f, .. }) => {
            assert_eq!(p3.instr_at(t as usize), Some(Instr::Done { value: false }), "a negated atom jumps to `false` when it holds");
            assert_eq!(p3.instr_at(f as usize), Some(Instr::Done { value: true }));
        }
        other => panic!("entry is not an atom: {other:?}"), // panic-ok: fixture
    }
    assert_eq!(kind.fields.len(), 2);
    println!("G44 tag=short_circuit or_atoms={} and_atoms={} not_instrs={}", rep.guard_atoms_evaluated, rep2.guard_atoms_evaluated, p3.len_instrs());
}

/// The commit-side claim: the churn pass reads exactly the atoms its two guards can reach,
/// every one of them charged, and the answer of every key is unchanged across the four
/// mode / direction combinations. The nanoseconds for this arm are published by
/// `tools/g42-run.sh` (wall-clock, load-gated); what lives here is the count.
#[test]
fn commit_pass_charges_every_atom_and_moves_no_verdict_across_the_four_arms() {
    const LEN: usize = 4_097;
    const WIDTH: usize = 17;
    let src = churn_policy(LEN);
    let mut intern = TextIntern::new();
    let parsed = parse_policy(&src, &mut intern).expect("parses"); // panic-ok: fixture
    let caps = Caps {
        max_window: LEN,
        max_horizon: LEN + 64,
        max_keys_per_rule: WIDTH,
        max_state_bytes_per_rule: 4_000_000,
        max_state_bytes_total: 32_000_000,
        key_materialization: KeyMaterialization::OnCommit,
        ..Caps::default()
    };
    let out = load(&parsed.policy, &caps, LEN + 64);
    assert_eq!((out.loaded.rules.len(), out.refusals.len()), (1, 0)); // panic-ok: fixture

    let store = churn_store(LEN, WIDTH);
    let mut rep = Report::new();
    let mut mon = jtl0::eval::Monitor::new(&out.loaded);
    let t = Instant::now();
    mon.commit(&out.loaded, &store, &mut rep);
    let commit_ns = t.elapsed().as_nanos() / LEN as u128;

    // `since[0..W]` folds two guards per committed event; both bodies are three atoms deep
    // at the churn fixture no atom can be skipped (the principal and resource of every event
    // equal the key it routes to, and `action` is the atom that decides), so the tally is
    // fixed at 6 atoms per event. A program that re-read an atom, or that lost the short
    // circuit, reddens this line instead of a benchmark.
    assert_eq!(rep.guard_evals, 2 * LEN as u64, "two guard evaluations per committed event");
    assert_eq!(
        rep.guard_atoms_evaluated,
        6 * LEN as u64,
        "the two bodies read {} atoms over {} events, not 6 per event",
        rep.guard_atoms_evaluated,
        LEN
    );
    println!(
        "G44 tag=commit_atoms events={} guard_evals={} guard_atoms_evaluated={} atoms_per_eval={:.2} \
         commit_ns_per_event={} (wall-clock authority: tools/g42-run.sh)",
        LEN,
        rep.guard_evals,
        rep.guard_atoms_evaluated,
        rep.guard_atoms_evaluated as f64 / rep.guard_evals as f64,
        commit_ns,
    );
    assert!(rep.guard_atoms_evaluated >= rep.guard_evals, "an evaluation read fewer than one atom");

    // The four arms, verdict class **and** witness positions.
    let mut answers: Vec<String> = Vec::new();
    for km in [KeyMaterialization::Lazy, KeyMaterialization::OnCommit] {
        for dir in [BuildDirection::SpanBounded, BuildDirection::FullForward] {
            let c = Caps { build_direction: dir, key_materialization: km, ..caps.clone() };
            let o = load(&parsed.policy, &c, LEN + 64);
            assert_eq!((o.loaded.rules.len(), o.refusals.len()), (1, 0)); // panic-ok: fixture
            let mut m = jtl0::eval::Monitor::new(&o.loaded);
            let mut r2 = Report::new();
            m.commit(&o.loaded, &store, &mut r2);
            let mut line = Vec::new();
            for k in 0..WIDTH {
                let cand = parsed
                    .policy
                    .schema
                    .build_event(
                        "release",
                        &[
                            ("principal", Value::Int(k as i64)),
                            ("resource", Value::Int(0)),
                            ("action", Value::Int(2)),
                        ],
                    )
                    .expect("build"); // panic-ok: fixture
                line.push(decide_until_definite(&mut m, &o.loaded, &store, "release_needs_read", &cand, &mut r2));
            }
            answers.push(line.join("|"));
        }
    }
    let divergent = answers.windows(2).filter(|w| w[0] != w[1]).count();
    println!("G44 tag=churn_invariance keys={WIDTH} combos=4 divergent_combos={divergent}");
    assert_eq!(divergent, 0, "the flat guard program changed a verdict or a witness position");

    // And on the generated corpora, keyed: verdict + witness positions across the four arms.
    let mut pairs = 0usize;
    let mut diverging = 0usize;
    for case in gen::corpus(SEED, 150).iter().map(keyed_case) {
        let horizon = 512.max(case.history.len() + 8);
        let mut arms: Vec<String> = Vec::new();
        for km in [KeyMaterialization::Lazy, KeyMaterialization::OnCommit] {
            for dir in [BuildDirection::SpanBounded, BuildDirection::FullForward] {
                let c = Caps {
                    key_materialization: km,
                    build_direction: dir,
                    max_keys_per_rule: 16,
                    max_state_bytes_per_rule: 2_097_152,
                    max_state_bytes_total: 33_554_432,
                    max_horizon: 4_096,
                    ..Caps::default()
                };
                let mut moved = jtl0::store::Store::with_reserve(horizon, horizon);
                for e in case.history.entries() {
                    moved.append_fields(&case.policy.schema, e.kind(), case.history.fields(e)).expect("horizon"); // panic-ok: fixture
                }
                let o = load(&case.policy, &c, horizon);
                if !o.accepted() {
                    arms.push("not-loaded".to_string());
                    continue;
                }
                let rule_id = case.policy.rules[case.rule_idx].id.clone();
                arms.push(arm(&o.loaded, &moved, &rule_id, &case.candidate));
            }
        }
        pairs += 1;
        if arms.windows(2).any(|w| w[0] != w[1]) {
            diverging += 1;
            println!("G44 DIVERGE case={}: {arms:?}", case.label);
        }
    }
    println!("G44 tag=invariance cases={pairs} divergences={diverging}");
    assert_eq!(diverging, 0, "the flat guard program changed a verdict or witness on the corpora");
    assert!(pairs >= 150, "the invariance arm compared only {pairs} cases");
}

const CHURN: &str = "\
event read(principal: int, resource: int, action: int)
event edit(principal: int, resource: int, action: int)
event release(principal: int, resource: int, action: int)
guard not_edit { !(principal == key.principal && resource == key.resource && action == 1) }
guard same_read { principal == key.principal && resource == key.resource && action == 0 }
";

fn churn_policy(len: usize) -> String {
    let mut s = String::from(CHURN);
    s.push_str(&format!(
        "require release_needs_read on release partition by principal, resource horizon {} \
         not_edit since[0..{len}] same_read ;\n",
        len + 64
    ));
    s
}

fn churn_store(len: usize, width: usize) -> jtl0::store::Store {
    let src = churn_policy(len);
    let mut intern = TextIntern::new();
    let parsed = parse_policy(&src, &mut intern).expect("parses"); // panic-ok: fixture
    let schema = &parsed.policy.schema;
    let mut store = jtl0::store::Store::with_reserve(len + 64, len + 64);
    for i in 0..len {
        let kind = if i % 7 == 3 { "edit" } else { "read" };
        let ev = schema
            .build_event(
                kind,
                &[
                    ("principal", Value::Int((i % width) as i64)),
                    ("resource", Value::Int(0)),
                    ("action", Value::Int(if kind == "edit" { 1 } else { 0 })),
                ],
            )
            .expect("build"); // panic-ok: fixture
        store.append_owned(schema, ev).expect("horizon"); // panic-ok: fixture
    }
    store
}

fn decide_until_definite(
    mon: &mut jtl0::eval::Monitor,
    loaded: &jtl0::admit::LoadedPolicy,
    store: &jtl0::store::Store,
    rule_id: &str,
    cand: &Event,
    rep: &mut Report,
) -> String {
    for _ in 1..=400 {
        let v = mon.decide(loaded, store, rule_id, cand, 200, rep);
        if !v.is_uncertified() {
            return render_verdict(&v);
        }
    }
    "uncertified(budget)".to_string()
}

fn render_verdict(v: &jtl0::eval::Verdict) -> String {
    use jtl0::eval::Verdict;
    match v {
        Verdict::Allow => "allow".to_string(),
        Verdict::Deny(d) => {
            let mut pos: Vec<u32> = d.payload().witness.positions.clone();
            pos.sort_unstable();
            format!("deny[{}]", pos.iter().map(|p| p.to_string()).collect::<Vec<String>>().join(","))
        }
        Verdict::Uncertified(u) => format!("uncertified({:?})", u.why),
    }
}

fn arm(loaded: &jtl0::admit::LoadedPolicy, store: &jtl0::store::Store, rule_id: &str, cand: &Event) -> String {
    let mut mon = jtl0::eval::Monitor::new(loaded);
    let mut rep = Report::new();
    mon.commit(loaded, store, &mut rep);
    for _ in 1..=400 {
        let v = mon.decide(loaded, store, rule_id, cand, 200, &mut rep);
        let s = render_verdict(&v);
        if !v.is_uncertified() {
            return s;
        }
    }
    "uncertified(budget)".to_string()
}

fn keyed_case(case: &gen::Case) -> gen::Case {
    let mut c = case.clone();
    let r = &mut c.policy.rules[c.rule_idx];
    r.applies_to = Some(r.applies_to.unwrap_or(c.candidate.kind));
    r.partition = Some(jtl0::admit::PartitionDecl { keys: vec!["n".to_string()], feeds: Vec::new() });
    c
}
