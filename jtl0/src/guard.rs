// Copyright (c) Microsoft Corporation.
// Licensed under the MIT License.

//! Per-event guards, and the **resolvability side condition**.
//!
//! A comparison semantics that answers *false for an unresolved operand answers it that
//! way for **both** `Eq` and `Neq`, so `Neq` is not the classical negation of `Eq`, and
//! per-event negation silently under-denies. The duality law holds only under
//! `atoms_resolved`.
//!
//! This kernel closes that class at load instead of carrying the hypothesis:
//! 1. every field named by a guard must be declared on **every** event kind
//!    guard can be interpreted against (the scanner interprets every guard at every
//!    event), otherwise `admit` raises [`GuardError::UnresolvedField`];
//! 2. [`compile`] rewrites field *names* into validated field *indices*;
//! 3. `Store::append` type-checks events against the schema, so a compiled index can
//!    never be out of range at runtime.
//!
//! Consequence: [`Guard::eval`] is classical Boolean logic over a total atom
//! interpretation, which is why per-event `!` is sound here — and only here.

use crate::value::{Sort, Value};
use alloc::boxed::Box;
use alloc::format;
use alloc::string::{String, ToString};
use alloc::vec::Vec;
use core::fmt;

pub type GuardId = u32;

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum CmpOp {
    Eq,
    Ne,
    Lt,
    Le,
    Gt,
    Ge,
}

impl CmpOp {
    pub fn is_ordering(&self) -> bool {
        !matches!(self, CmpOp::Eq | CmpOp::Ne)
    }
    pub fn glyph(&self) -> &'static str {
        match self {
            CmpOp::Eq => "==",
            CmpOp::Ne => "!=",
            CmpOp::Lt => "<",
            CmpOp::Le => "<=",
            CmpOp::Gt => ">",
            CmpOp::Ge => ">=",
        }
    }
}

/// Author-form guard operand: a field *name* (resolved at load), a partition-key
/// coordinate (`key.<field>`, resolved to a coordinate slot of the rule's key tuple), or
/// a literal.
#[derive(Clone, PartialEq, Eq, Debug)]
pub enum Operand {
    Field(String),
    /// `key.<field>`: the value of `field` **in the key this carrier belongs to**. Legal
    /// only in a guard used by a partitioned rule whose key tuple contains `field`
    /// (`admit` refuses otherwise); resolved at load against every declared kind, like
    /// any other field, so the L4 side condition still holds.
    KeyField(String),
    Lit(Value),
}

#[derive(Clone, PartialEq, Eq, Debug)]
pub struct Atom {
    pub lhs: Operand,
    pub op: CmpOp,
    pub rhs: Operand,
}

#[derive(Clone, PartialEq, Eq, Debug)]
pub enum GuardNode {
    True,
    False,
    Atom(Atom),
    And(Box<GuardNode>, Box<GuardNode>),
    Or(Box<GuardNode>, Box<GuardNode>),
    /// Per-event negation (`!` glyph). Sound because resolvability is enforced at
    /// load — see the module comment. Whole-language complement (`~`) is a *pattern*
    /// node and is a different thing entirely.
    Not(Box<GuardNode>),
}

/// A named per-event guard.
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct Guard {
    pub id: GuardId,
    pub name: String,
    pub root: GuardNode,
}

impl Guard {
    pub fn new(id: GuardId, name: &str, root: GuardNode) -> Self {
        Self { id, name: name.to_string(), root }
    }
}

/// Builder helpers (there is no parser in this slice).
pub fn g_true() -> GuardNode {
    GuardNode::True
}
pub fn g_false() -> GuardNode {
    GuardNode::False
}
pub fn g_field(name: &str) -> Operand {
    Operand::Field(name.to_string())
}
pub fn g_key_field(name: &str) -> Operand {
    Operand::KeyField(name.to_string())
}
pub fn g_lit(v: Value) -> Operand {
    Operand::Lit(v)
}
pub fn g_cmp(lhs: Operand, op: CmpOp, rhs: Operand) -> GuardNode {
    GuardNode::Atom(Atom { lhs, op, rhs })
}
pub fn g_eq(lhs: Operand, rhs: Operand) -> GuardNode {
    g_cmp(lhs, CmpOp::Eq, rhs)
}
pub fn g_ne(lhs: Operand, rhs: Operand) -> GuardNode {
    g_cmp(lhs, CmpOp::Ne, rhs)
}
pub fn g_and(a: GuardNode, b: GuardNode) -> GuardNode {
    GuardNode::And(Box::new(a), Box::new(b))
}
pub fn g_or(a: GuardNode, b: GuardNode) -> GuardNode {
    GuardNode::Or(Box::new(a), Box::new(b))
}
pub fn g_not(a: GuardNode) -> GuardNode {
    GuardNode::Not(Box::new(a))
}

/// Why a guard is not well-formed. All of these are **load errors**.
#[derive(Clone, PartialEq, Eq, Debug)]
pub enum GuardError {
    /// The resolvability side condition: `field` is named by the guard but is not
    /// declared on event kind `kind`. Never silently false.
    UnresolvedField { guard: String, field: String, kind: String },
    /// `Sort::orderable` says no.
    OrderingOnUnorderedSort { guard: String, field: String, sort: Sort },
    /// Literal sort does not match the field it is compared to, or the two operands
    /// are of different sorts.
    SortMismatch { guard: String, lhs: Sort, rhs: Sort },
    /// Both operands of an atom are literals: constant-foldable, and a sign
    /// author meant a field. Refused so `atoms()` stays meaningful.
    LiteralOnlyAtom { guard: String },
}

impl fmt::Display for GuardError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        // Guard, field and kind names are caller-chosen text (the Rust builders take any `String`),
        // and this message is read by an operator — either directly or inside a load refusal's
        // `measured`. Escape them at this rendering boundary (audit injection).
        use crate::render::escape_control as esc;
        match self {
            GuardError::UnresolvedField { guard, field, kind } => write!(
                f,
                "guard `{}` references field `{}` which event kind `{}` does not declare",
                esc(guard),
                esc(field),
                esc(kind)
            ),
            GuardError::OrderingOnUnorderedSort { guard, field, sort } => write!(
                f,
                "guard `{}` orders field `{}` of sort {sort:?}; ordering is legal only on Decimal/Int",
                esc(guard),
                esc(field)
            ),
            GuardError::SortMismatch { guard, lhs, rhs } => {
                write!(f, "guard `{}` compares {lhs:?} with {rhs:?}", esc(guard))
            }
            GuardError::LiteralOnlyAtom { guard } => {
                write!(f, "guard `{}` has an atom with two literals and no field", esc(guard))
            }
        }
    }
}

/// Compiled (load-validated) operand: field *index* into the event's value vector,
/// partition-key coordinate reference (stored as the **field index in this kind**, which
/// `partition::KeyCtx::coord_of_field` turns into a coordinate slot at commit time), or
/// literal.
#[derive(Clone, PartialEq, Eq, Debug)]
pub enum COperand {
    Field(u8),
    KeyField(u8),
    Lit(Value),
}

#[derive(Clone, PartialEq, Eq, Debug)]
pub struct CAtom {
    pub lhs: COperand,
    pub op: CmpOp,
    pub rhs: COperand,
}

#[derive(Clone, PartialEq, Eq, Debug)]
pub enum CGuardNode {
    True,
    False,
    Atom(CAtom),
    And(Box<CGuardNode>, Box<CGuardNode>),
    Or(Box<CGuardNode>, Box<CGuardNode>),
    Not(Box<CGuardNode>),
}

// ----: the flat per-kind guard program (gate G44) --------------------------------------
//
// What a commit actually needs from a guard is a *decision*, not a tree. The earlier hot
// path walked the `CGuardNode` tree per committed event: a `Box` chase per connective,
// `match` on the operand shape per operand, and an `Option<bool>` plumbed up through every
// node. All three were facts already known at load — the shape, the operand slots,
// short-circuit structure — and re-derived at every event. the earlier route flattening
// (`partition::route_into`, gate G32) is the template: decide the shape at load, keep one
// contiguous table, and let the hot path read slots out of it.
//
// Three load-time decisions, one per kind
//
// * **operands are addressed, not matched.** `FlatOperand::Field(i)` is the i-th declared
//   field of *this kind*; `Lit(i)` indexes the program's own literal table.
// * **`Not` is gone.** Negation is pushed to the jump targets: a negated sub-expression
//   simply swaps the two targets its atoms jump to, which is De Morgan applied to control
//   flow instead of to the tree. Legal because this module's premise makes `Ne`
//   classical negation of `Eq` (resolvability is enforced at load) — the same premise that
//   makes per-event `!` a real node. So the instruction set has no `Not` and no stack.
// * **short circuit is encoded in the jumps.** Each atom instruction names the pc to go
//   when it is true and the pc to go to when it is false. There is no accumulator, so an
//   atom that cannot change the answer is never read.

/// Where one operand of a flat atom comes from, resolved for **this kind** at load.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum FlatOperand {
    /// Field index in the current event kind (`Store::append` typed the event against
    /// this kind, so the index is in range for every event this program runs on).
    Field(u16),
    /// A `key.<name>` reference: still a *field* index in this kind, because
    /// field-to-coordinate mapping belongs to the rule (`partition::KeyCtx::coord_of_field`)
    /// and one guard body is shared by every rule that references it.
    KeyField(u16),
    /// Index into this program's literal table.
    Lit(u16),
}

/// An atom decoded out of its instruction slot (gate G44 inspects programs through this;
/// the program itself keeps the three fields inline in the instruction, so evaluating an atom
/// is one array read, not two).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct FlatAtom {
    pub lhs: FlatOperand,
    pub op: CmpOp,
    pub rhs: FlatOperand,
}

/// One instruction. Both branches are explicit, so the per-event loop is: read one slot
/// one contiguous array, evaluate the atom, jump.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Instr {
    Atom { lhs: FlatOperand, op: CmpOp, rhs: FlatOperand, t: u16, f: u16 },
    Done { value: bool },
}

/// The two answer slots every program starts with, so a tree that decides nothing (
/// literal `true`/`false` construct body) still has a pc to return.
const DONE_FALSE: u16 = 0;
const DONE_TRUE: u16 = 1;

/// The `Vec` header each of a program's three tables costs. Named because the reserve
/// prediction has to add it, and gate G44 asserts the prediction equals the holding.
pub const PROGRAM_TABLE_HEADER_BYTES: usize = 24;

/// A guard body frozen into a linear, jump-threaded program **for one event kind**.
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct GuardProgram {
    /// Slots 0 and 1 are the two answers; the atom instructions follow, each carrying its
    /// own operands inline.
    instrs: Vec<Instr>,
    lits: Vec<Value>,
    entry: u16,
}

/// Predicted bytes of one program from the counts the load already has. Kept next
/// [`GuardProgram::bytes_held`] so the pair is the thing G44 asserts.
pub fn program_reserve_bytes(atoms: usize, lits: usize) -> usize {
    // Two answer slots plus one instruction per atom — the atom's three fields live **in**
    // instruction, so an atom costs one slot and one array read, not two of each. The literal
    // table holds exactly the literal operands of the body.
    (2 + atoms) * core::mem::size_of::<Instr>()
        + lits * core::mem::size_of::<Value>()
        + 2 * PROGRAM_TABLE_HEADER_BYTES
}

impl GuardProgram {
    /// Flatten a load-validated tree. `atoms`/`lits` are the counts `compile` derived
    /// the **author** body, and they size the tables exactly (`with_capacity`, never
    /// `reserve`), which is what makes `bytes_held == program_reserve_bytes`.
    fn build(tree: &CGuardNode, atoms: usize, lits: usize) -> GuardProgram {
        let mut p = GuardProgram {
            instrs: Vec::with_capacity(2 + atoms),
            lits: Vec::with_capacity(lits),
            entry: DONE_FALSE,
        };
        p.instrs.push(Instr::Done { value: false });
        p.instrs.push(Instr::Done { value: true });
        p.entry = p.emit(tree, DONE_TRUE, DONE_FALSE, false);
        p
    }

    /// Emit the code for `node`, returning the pc of its first instruction. The
    /// continuation is emitted **before** the test, so every jump target is already
    /// known index — no backpatching, no fixups.
    ///
    /// `neg` is the pending negation. It is applied by swapping the two targets at this
    /// node, which is why the recursion into the children carries no negation of their
    /// own and why the program needs no `Not` instruction.
    fn emit(&mut self, node: &CGuardNode, t: u16, f: u16, neg: bool) -> u16 {
        let (t, f) = if neg { (f, t) } else { (t, f) };
        match node {
            CGuardNode::True => t,
            CGuardNode::False => f,
            CGuardNode::Not(a) => self.emit(a, t, f, true),
            CGuardNode::And(a, b) => {
                let pb = self.emit(b, t, f, false);
                self.emit(a, pb, f, false)
            }
            CGuardNode::Or(a, b) => {
                let pb = self.emit(b, t, f, false);
                self.emit(a, t, pb, false)
            }
            CGuardNode::Atom(ca) => {
                let lhs = flat_operand(&ca.lhs, &mut self.lits);
                let rhs = flat_operand(&ca.rhs, &mut self.lits);
                let pc = self.instrs.len() as u16;
                self.instrs.push(Instr::Atom { lhs, op: ca.op, rhs, t, f });
                pc
            }
        }
    }

    fn flat_op<'a>(
        &'a self,
        op: &FlatOperand,
        ev: crate::value::EventRef<'a>,
        key: Option<&'a crate::partition::KeyCtx<'a>>,
    ) -> Option<&'a Value> {
        match op {
            FlatOperand::Field(i) => ev.fields.get(*i as usize),
            FlatOperand::Lit(i) => self.lits.get(*i as usize),
            FlatOperand::KeyField(i) => {
                let k = key?;
                let slot = *k.coord_of_field.get(*i as usize)?;
                if slot == crate::partition::NO_COORD {
                    return None;
                }
                k.values.get(slot as usize)
            }
        }
    }

    /// Run the program. `None` means an index escaped the load-time checks — an
    /// admit / schema invariant violation, loud rather than `false` (see the module
    /// comment); a malformed program is refused the same way.
    fn run(
        &self,
        ev: crate::value::EventRef<'_>,
        key: Option<&crate::partition::KeyCtx<'_>>,
        atoms_evaluated: &mut u64,
    ) -> Option<bool> {
        let mut pc = self.entry as usize;
        loop {
            match *self.instrs.get(pc)? {
                Instr::Done { value } => return Some(value),
                Instr::Atom { lhs, op, rhs, t, f } => {
                    let l = self.flat_op(&lhs, ev, key)?;
                    let r = self.flat_op(&rhs, ev, key)?;
                    // The counter that proves the short circuit is load-decided rather
                    // than lucky: it counts the atoms the program actually read.
                    *atoms_evaluated += 1;
                    pc = if apply_cmp(l, op, r) { t as usize } else { f as usize };
                }
            }
        }
    }

    fn count_lits(node: &GuardNode) -> usize {
        match node {
            GuardNode::True | GuardNode::False => 0,
            GuardNode::Atom(a) => {
                usize::from(matches!(a.lhs, Operand::Lit(_))) + usize::from(matches!(a.rhs, Operand::Lit(_)))
            }
            GuardNode::And(a, b) | GuardNode::Or(a, b) => {
                Self::count_lits(a) + Self::count_lits(b)
            }
            GuardNode::Not(a) => Self::count_lits(a),
        }
    }

    /// Bytes the two tables hold, measured from live capacities.
    pub fn bytes_held(&self) -> usize {
        self.instrs.capacity() * core::mem::size_of::<Instr>()
            + self.lits.capacity() * core::mem::size_of::<Value>()
            + 2 * PROGRAM_TABLE_HEADER_BYTES
    }

    /// The program's instruction count and atom count, for the gate's shape claim.
    pub fn len_instrs(&self) -> usize {
        self.instrs.len()
    }
    pub fn len_atoms(&self) -> usize {
        self.instrs.iter().filter(|i| matches!(i, Instr::Atom { .. })).count()
    }
    pub fn entry(&self) -> usize {
        self.entry as usize
    }
    /// The instruction at `pc` (gate G44 inspects the shape a load produced).
    pub fn instr_at(&self, pc: usize) -> Option<Instr> {
        self.instrs.get(pc).copied()
    }
    /// The `i`-th atom of the program, decoded from its instruction (gate G44 asserts
    /// per-kind operand slots differ).
    pub fn atom_at(&self, i: usize) -> Option<FlatAtom> {
        match *self.instrs.get(i)? {
            Instr::Atom { lhs, op, rhs, .. } => Some(FlatAtom { lhs, op, rhs }),
            Instr::Done { .. } => None,
        }
    }
    /// Number of literal slots the program holds (gate G44's byte triple).
    pub fn len_lits(&self) -> usize {
        self.lits.len()
    }
}

/// Resolve a compiled operand into a flat slot, cloning any literal into the program's
/// literal table.
fn flat_operand(op: &COperand, lits: &mut Vec<Value>) -> FlatOperand {
    match op {
        COperand::Field(i) => FlatOperand::Field(*i as u16),
        COperand::KeyField(i) => FlatOperand::KeyField(*i as u16),
        COperand::Lit(v) => {
            lits.push(v.clone());
            FlatOperand::Lit((lits.len() - 1) as u16)
        }
    }
}

/// A guard frozen against a schema: one **flat program** per declared event kind, each
/// with field references resolved to validated indices for that kind. At runtime the atom
/// interpretation is total for any event that passed `Store::append` typing.
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct CompiledGuard {
    pub id: GuardId,
    pub name: String,
    /// Indexed by event-kind id.
    pub per_kind: Vec<GuardProgram>,
    pub atoms: usize,
    /// Interned text symbols referenced (report only).
    pub text_syms: usize,
    /// the bytes these programs were **predicted** to need, from the author body's
    /// atom and literal counts times the declared kind count. Gate G44 asserts it equals
    /// [`CompiledGuard::bytes_held`], the same discipline as every other table a fix added
    /// (`route_index_bytes` in, the tuple ledger in).
    pub program_reserve_bytes: usize,
}

impl CompiledGuard {
    /// Bytes the per-kind program table holds, measured from live capacities.
    pub fn bytes_held(&self) -> usize {
        self.per_kind.iter().map(|p| p.bytes_held()).sum()
    }
}

/// Resolve + type-check a guard against **every** declared kind, then compile one flat
/// program per kind. This is where the resolvability side condition is enforced: an
/// unresolved field is a `GuardError`, i.e. a load error, never a false atom.
pub fn compile(guard: &Guard, schema: &crate::value::Schema) -> Result<CompiledGuard, GuardError> {
    // Pass 1: resolvability + typing against every kind.
    for kind in schema.kinds() {
        check_kind(&guard.name, &guard.root, kind)?;
    }
    // Pass 2: resolve names to that kind's field indices, then flatten.
    let atoms = count_atoms(&guard.root);
    let lits = GuardProgram::count_lits(&guard.root);
    let mut per_kind = Vec::with_capacity(schema.kinds().len());
    for kind in schema.kinds() {
        let tree = build(&guard.name, &guard.root, kind)?;
        per_kind.push(GuardProgram::build(&tree, atoms, lits));
    }
    let program_reserve_bytes = per_kind.len() * program_reserve_bytes(atoms, lits);
    Ok(CompiledGuard {
        id: guard.id,
        name: guard.name.clone(),
        per_kind,
        atoms,
        text_syms: count_text_syms(&guard.root),
        program_reserve_bytes,
    })
}

/// The load-validated **tree** form, one body per kind. `compile` builds this on the way
/// the program and drops it; gate G44 uses it as the reference the flat program must agree
/// with, which is why the flatten step cannot quietly change an atom's meaning.
pub fn compile_tree(guard: &Guard, schema: &crate::value::Schema) -> Result<Vec<CGuardNode>, GuardError> {
    for kind in schema.kinds() {
        check_kind(&guard.name, &guard.root, kind)?;
    }
    let mut per_kind = Vec::with_capacity(schema.kinds().len());
    for kind in schema.kinds() {
        per_kind.push(build(&guard.name, &guard.root, kind)?);
    }
    Ok(per_kind)
}

fn check_kind(gname: &str, node: &GuardNode, kind: &crate::value::EventKind) -> Result<(), GuardError> {
    match node {
        GuardNode::True | GuardNode::False => Ok(()),
        GuardNode::And(a, b) | GuardNode::Or(a, b) => {
            check_kind(gname, a, kind)?;
            check_kind(gname, b, kind)
        }
        GuardNode::Not(a) => check_kind(gname, a, kind),
        GuardNode::Atom(atom) => {
            if matches!((&atom.lhs, &atom.rhs), (Operand::Lit(_), Operand::Lit(_))) {
                return Err(GuardError::LiteralOnlyAtom {
                    guard: gname.to_string(),
                });
            }
            let sort_of = |op: &Operand| -> Result<Sort, GuardError> {
                match op {
                    Operand::Field(name) | Operand::KeyField(name) => match field_sort(kind, name) {
                        Some(s) => Ok(s),
                        None => Err(GuardError::UnresolvedField {
                            guard: gname.to_string(),
                            field: name.clone(),
                            kind: kind.name.clone(),
                        }),
                    },
                    Operand::Lit(v) => Ok(v.sort()),
                }
            };
            let ls = sort_of(&atom.lhs)?;
            let rs = sort_of(&atom.rhs)?;
            if ls != rs {
                return Err(GuardError::SortMismatch {
                    guard: gname.to_string(),
                    lhs: ls,
                    rhs: rs,
                });
            }
            if atom.op.is_ordering() && !ls.orderable() {
                let field_name = match (&atom.lhs, &atom.rhs) {
                    (Operand::Field(n), _)
                    | (_, Operand::Field(n))
                    | (Operand::KeyField(n), _)
                    | (_, Operand::KeyField(n)) => n.clone(),
                    _ => "<expr>".to_string(),
                };
                return Err(GuardError::OrderingOnUnorderedSort {
                    guard: gname.to_string(),
                    field: field_name,
                    sort: ls,
                });
            }
            Ok(())
        }
    }
}

fn field_sort(kind: &crate::value::EventKind, name: &str) -> Option<Sort> {
    kind.fields.iter().find(|f| f.name == name).map(|f| f.sort)
}

fn build(gname: &str, node: &GuardNode, kind: &crate::value::EventKind) -> Result<CGuardNode, GuardError> {
    Ok(match node {
        GuardNode::True => CGuardNode::True,
        GuardNode::False => CGuardNode::False,
        GuardNode::And(a, b) => CGuardNode::And(
            Box::new(build(gname, a, kind)?),
            Box::new(build(gname, b, kind)?),
        ),
        GuardNode::Or(a, b) => CGuardNode::Or(
            Box::new(build(gname, a, kind)?),
            Box::new(build(gname, b, kind)?),
        ),
        GuardNode::Not(a) => CGuardNode::Not(Box::new(build(gname, a, kind)?)),
        GuardNode::Atom(atom) => {
            let l = build_operand(gname, &atom.lhs, kind)?;
            let r = build_operand(gname, &atom.rhs, kind)?;
            CGuardNode::Atom(CAtom { lhs: l, op: atom.op, rhs: r })
        }
    })
}

/// Resolve a field name to an index **in this kind**. Pass 1 already proved the name
/// exists in every kind; a mismatch here is a bug in pass ordering, reported as an
/// unresolved field rather than panicked on.
fn build_operand(gname: &str, op: &Operand, kind: &crate::value::EventKind) -> Result<COperand, GuardError> {
    match op {
        Operand::Lit(v) => Ok(COperand::Lit(v.clone())),
        Operand::Field(name) | Operand::KeyField(name) => match kind.field_index(name) {
            Some(i) => Ok(match op {
                Operand::KeyField(_) => COperand::KeyField(i as u8),
                _ => COperand::Field(i as u8),
            }),
            None => Err(GuardError::UnresolvedField {
                guard: gname.to_string(),
                field: name.clone(),
                kind: kind.name.clone(),
            }),
        },
    }
}

/// The `key.<field>` names a guard body references. `admit` uses these to prove every
/// such name is a coordinate of the rule that reads the guard.
pub fn key_refs(node: &GuardNode, out: &mut Vec<String>) {
    match node {
        GuardNode::True | GuardNode::False => {}
        GuardNode::Atom(a) => {
            for op in [&a.lhs, &a.rhs] {
                if let Operand::KeyField(n) = op {
                    if !out.contains(n) {
                        out.push(n.clone());
                    }
                }
            }
        }
        GuardNode::And(a, b) | GuardNode::Or(a, b) => {
            key_refs(a, out);
            key_refs(b, out);
        }
        GuardNode::Not(a) => key_refs(a, out),
    }
}

fn count_text_syms(node: &GuardNode) -> usize {
    match node {
        GuardNode::True | GuardNode::False => 0,
        GuardNode::Atom(a) => [&a.lhs, &a.rhs]
            .iter()
            .filter(|o| {
                matches!(
                    o,
                    Operand::Lit(Value::Text(_) | Value::UninternedText(_))
                )
            })
            .count(),
        GuardNode::And(a, b) | GuardNode::Or(a, b) => count_text_syms(a) + count_text_syms(b),
        GuardNode::Not(a) => count_text_syms(a),
    }
}

impl CompiledGuard {
    /// Total classical interpretation, run as the flat program for the event's kind.
    /// `None` means an index escaped the load-time checks — an admit invariant violation,
    /// which callers must treat as a hard failure, never as `false` (that conversion is
    /// the bug class this module exists to prevent).
    pub fn eval(&self, ev: crate::value::EventRef<'_>) -> Option<bool> {
        self.eval_keyed(ev, None)
    }

    /// Like [`CompiledGuard::eval`], with the key this carrier belongs to. A compiled
    /// `key.<field>` atom has no meaning without it, and `admit` guarantees it is only
    /// ever asked for inside a partitioned rule's commit.
    pub fn eval_keyed(
        &self,
        ev: crate::value::EventRef<'_>,
        key: Option<&crate::partition::KeyCtx<'_>>,
    ) -> Option<bool> {
        let p = self.per_kind.get(ev.kind as usize)?;
        let mut uncounted = 0u64;
        p.run(ev, key, &mut uncounted)
    }

    /// The commit / decide hot path: the same interpretation, tallying the atoms the program
    /// actually read into `Report::guard_atoms_evaluated`. That counter is what lets
    /// reader see the short circuit was decided at load rather than got lucky on this
    /// event: a guard of `n` atoms that folded on its first atom charged one.
    pub fn eval_keyed_charged(
        &self,
        ev: crate::value::EventRef<'_>,
        key: Option<&crate::partition::KeyCtx<'_>>,
        rep: &mut crate::report::Report,
    ) -> Option<bool> {
        let p = self.per_kind.get(ev.kind as usize)?;
        p.run(ev, key, &mut rep.guard_atoms_evaluated)
    }

    /// Like [`CompiledGuard::eval`] but panics on an admit invariant violation
    /// instead of letting it become a silent verdict.
    pub fn eval_resolved(&self, ev: crate::value::EventRef<'_>) -> bool {
        self.eval_resolved_keyed(ev, None)
    }

    pub fn eval_resolved_keyed(
        &self,
        ev: crate::value::EventRef<'_>,
        key: Option<&crate::partition::KeyCtx<'_>>,
    ) -> bool {
        self.eval_keyed(ev, key)
            .expect("guard atom unresolved at runtime: admit/schema invariant violated") // panic-ok: an admit / schema invariant, documented above `eval`; converting it to `false` is the under-deny bug this module exists to prevent
    }

    /// The carrier-fold form of [`CompiledGuard::eval_resolved_keyed`], charging the atoms
    /// it read. Every commit site in `state.rs` uses this one, so the guard term of
    /// commit pass is a published quantity (gate G42's decomposition, gate G44's bound).
    pub fn eval_resolved_commit(
        &self,
        ev: crate::value::EventRef<'_>,
        key: Option<&crate::partition::KeyCtx<'_>>,
        rep: &mut crate::report::Report,
    ) -> bool {
        self.eval_keyed_charged(ev, key, rep)
            .expect("guard atom unresolved at runtime: admit/schema invariant violated") // panic-ok: same invariant as `eval_resolved_keyed`
    }
}

/// G6 mutation control (gate machinery, not semantics). With
/// `--features fault-guard-lt`, `<` is compiled as `<=`. Off by default; shows
/// the red run. Nothing else in the crate branches on this feature.
fn fault_guard_lt(op: CmpOp) -> CmpOp {
    #[cfg(feature = "fault-guard-lt")]
    if op == CmpOp::Lt {
        return CmpOp::Le;
    }
    op
}

/// The atom semantics. Note `Ne` is the classical negation of `Eq` **because both
/// operands are guaranteed resolved**; the ordering arms require same-sort values.
pub fn apply_cmp(lhs: &Value, op: CmpOp, rhs: &Value) -> bool {
    let op = fault_guard_lt(op);
    match op {
        // `Eq` / `Ne` on text is symbol identity, and symbol identity is **(id, table)**: two pools
        // mint id 0 for different spellings, so a `who == "bob"` atom matching an `alice` minted in
        // another table is the cross-table false deny. `Value`'s derived `Eq` carries the table; the
        // mutation control `fault-symbol-table-ignored` puts the id-only answer back.
        #[cfg(feature = "fault-symbol-table-ignored")]
        CmpOp::Eq => crate::value::text_eq_blind(lhs, rhs),
        #[cfg(feature = "fault-symbol-table-ignored")]
        CmpOp::Ne => !crate::value::text_eq_blind(lhs, rhs),
        #[cfg(not(feature = "fault-symbol-table-ignored"))]
        CmpOp::Eq => lhs == rhs,
        #[cfg(not(feature = "fault-symbol-table-ignored"))]
        CmpOp::Ne => lhs != rhs,
        CmpOp::Le | CmpOp::Lt | CmpOp::Ge | CmpOp::Gt => match lhs.partial_cmp_same(rhs) {
            Some(o) => match op {
                CmpOp::Lt => o == core::cmp::Ordering::Less,
                CmpOp::Le => o != core::cmp::Ordering::Greater,
                CmpOp::Gt => o == core::cmp::Ordering::Greater,
                _ => o != core::cmp::Ordering::Less,
            },
            // Unrepresentable after admit (ordering only on Decimal / Int, same sort).
            None => false,
        },
    }
}

/// Number of comparison atoms in an author guard (reserve input;
/// `guard_atoms_total <= 8`).
pub fn count_atoms(node: &GuardNode) -> usize {
    match node {
        GuardNode::True | GuardNode::False => 0,
        GuardNode::Atom(_) => 1,
        GuardNode::And(a, b) | GuardNode::Or(a, b) => count_atoms(a) + count_atoms(b),
        GuardNode::Not(a) => count_atoms(a),
    }
}

pub fn render_guard(node: &GuardNode) -> String {
    match node {
        GuardNode::True => "true".into(),
        GuardNode::False => "false".into(),
        GuardNode::Atom(a) => format!("{} {} {}", render_operand(&a.lhs), a.op.glyph(), render_operand(&a.rhs)),
        GuardNode::And(a, b) => format!("({} && {})", render_guard(a), render_guard(b)),
        GuardNode::Or(a, b) => format!("({} || {})", render_guard(a), render_guard(b)),
        GuardNode::Not(a) => format!("!{}", render_guard(a)),
    }
}

pub fn render_operand(op: &Operand) -> String {
    match op {
        Operand::Field(n) => n.clone(),
        Operand::KeyField(n) => format!("key.{n}"),
        Operand::Lit(v) => v.to_string(),
    }
}
