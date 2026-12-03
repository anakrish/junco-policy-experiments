// Copyright (c) Microsoft Corporation.
// Licensed under the MIT License.

//! Immutable append-only history with a revision counter, a declared horizon,
//! retention / truncation as an explicit mutation.
//!
//! Positions are **absolute**: an event's position never changes when the front of
//! history is truncated, so witnesses and maintained state stay meaningful across
//! retention (`dropped` counts events that aged out, which is what makes
//! `Uncertified(Truncated)` checkable rather than inferred).
//!
//! # The field pool
//!
//! A [`Store`] does **not** own one `Vec<Value>` per retained event. It owns
//!
//! * `entries` — one [`Entry`] per retained event: its absolute position, its declared kind
//!   id, and a `(offset, len)` slot naming where its field values live;
//! * `pool` — one flat `Vec<Value>` holding the field values of every retained event,
//!   reserved once from a **declared** byte bound ([`Store::with_pool`],
//!   [`field_pool_bytes_for`], `Caps::max_field_pool_bytes` at load).
//!
//! That is the shape gate G46 priced against the shipping one: **41 ns / event at 1.000
//! allocations per event** became **14 ns / event at 0.000**, with the read side unchanged (1 ns / event
//! either way). The old identity — `Store::field_blocks`, one heap block per event — is retired
//! with its replacement in the same commit: the counter is now the pool's
//! ([`Store::field_pool_len`] in use, [`Store::field_pool_reserved_bytes`] held,
//! [`Store::field_pool_peak_bytes`] peak beside the cumulative
//! [`Store::field_pool_values_appended`]), the bound is declared, and going past it is
//! **refusal** ([`StoreError::FieldPoolExceeded`]) rather than a growth — the same rule every
//! bounded table in this kernel follows (G26 / G32).
//!
//! Readers get slices, not owned vectors: [`Store::fields`] and [`Store::entry_ref`] hand out
//! `&[Value]` / [`EventRef`] borrowed from the pool, which is what lets `eval`, `partition`,
//! `guard`, `state`, `oracle` and `render` read a committed event without one allocation each.

use crate::value::{Event, EventRef, Schema, Value, MAX_FIELDS_PER_KIND};
use alloc::format;
use alloc::string::String;
use alloc::vec::Vec;

/// A committed event, tagged with its absolute position, and the slot that says where its
/// field values live in the store's field pool.
///
/// There is no per-entry allocation here by construction: the entry is a plain record in
/// backing vector, and `offset`/`len` address the pool. Both halves of the slot are `u32`
/// because the declared pool bound is what bounds them ([`Store::with_pool`]).
///
///  (lever 2): there is no `len` field.** An entry's field count *is* the declared
/// arity of its kind — [`Schema::check_fields`] refuses an event whose value count differs
/// `kind.fields.len()`, and `append_named` takes the count from the kind declaration itself — so
/// storing it was storing the same number twice. It now shares the word with the kind id:
/// low [`KIND_ID_BITS`] bits are the declared kind id, the bits above it are that kind's declared
/// arity, written by the store at append time from the schema in front of it. That makes
/// record 16 B instead of 24 B (**−8 B per retained event**) while leaving the reader seam
/// (`fields`, `entry_ref`) exactly as it was.
///
/// The derivation is total because the record has exactly two minters ([`Store::append_fields`],
/// [`Store::append_named`]) and both write the arity from the declaration after checking it; and
/// kind id too wide for the packing is a **refusal** ([`StoreError::KindIdExceeded`], counted by
/// [`Store::kind_id_refusals`]) rather than a silently truncated id.
#[derive(Clone, Copy, Debug)]
pub struct Entry {
    pub pos: u64,
    /// kind id in the low [`KIND_ID_BITS`] bits, declared arity above them (see [`pack_kind_arity`]).
    kind_arity: u32,
    /// Index of this event's first field value in the store's pool.
    pub offset: u32,
}

impl Entry {
    /// The declared kind id this entry was appended as — the id a guard plan and a route lookup
    /// are keyed on. Unpacked from [`Entry::kind_arity`]; identical to the id the caller handed
    /// [`Store::append_fields`], because a wider id is refused at append (
    /// [`StoreError::KindIdExceeded`]).
    pub fn kind(&self) -> u32 {
        self.kind_arity & KIND_ID_MASK
    }

    /// How many field values this entry owns: the **declared arity of its kind**, recorded at
    /// append time. Never read back from a schema, because the readers ([`Store::fields`],
    /// [`Store::entry_ref`]) do not have one — and it is never a guess, because the two minters
    /// write what the declaration said ([`Schema::check_fields`] is the enforcement).
    pub fn arity(&self) -> usize {
        (self.kind_arity >> KIND_ID_BITS) as usize
    }
}

/// How many bits of [`Entry`]'s kind word hold the kind id. The rest hold the kind's declared
/// arity, which is bounded by [`MAX_FIELDS_PER_KIND`] and so fits in the 16 bits left over with
/// room to spare ([`assert_kind_packing`]).
///
/// The consequence is a **declared ceiling on the kind id a store can retain**
/// [`MAX_ENTRY_KIND_ID`]. `Schema`'s own ceiling ([`crate::value::DEFAULT_MAX_EVENT_KINDS`] = 1 024,
/// caller-raiseable through `Caps::max_event_kinds`) sits far under it, and a kind id past it is
/// counted refusal, never a truncated id — the same rule [`Schema:add_kind'] follows for its own
/// table.
pub const KIND_ID_BITS: u32 = 16;

/// The largest kind id a store can hold: `(1 << KIND_ID_BITS) - 1` = **65 535**. Above it an append
/// is refused ([`StoreError::KindIdExceeded`]) and counted ([`Store::kind_id_refusals`]).
pub const MAX_ENTRY_KIND_ID: u32 = (1u32 << KIND_ID_BITS) - 1;

const KIND_ID_MASK: u32 = MAX_ENTRY_KIND_ID;

/// Pack a declared kind id and that kind's declared arity into [`Entry`]'s kind word.
const fn pack_kind_arity(kind: u32, arity: u32) -> u32 {
    (arity << KIND_ID_BITS) | kind
}

/// The packing's own bound, checked at compile time in a test
/// (`g49_entry_len_derive::the_record_is_16_bytes_and_the_packing_holds_the_schema_rule_caps`)
/// the arity must fit above the kind id, and 16 B must really be what the record costs.
///
/// [`Schema::check_fields`]: crate:value:Schema:check_fields
/// [`Schema::add_kind`]: crate:value:Schema:add_kind
const fn assert_kind_packing() {
    // arity occupies the (32 - KIND_ID_BITS) bits above the id
    assert!(MAX_FIELDS_PER_KIND as u32 <= (u32::MAX >> KIND_ID_BITS));
    assert!(core::mem::size_of::<Entry>() == 16);
}

// A packing assertion that never runs checks nothing: this was a `const fn` no one called, so
// the record layout was proved only by a gate that re-derives the same numbers. This is the
// call, evaluated at compile time — `Entry` changing size, or arity no longer fitting above the
// kind id, now fails the build instead of failing a gate later.
const _: () = assert_kind_packing();

/// why the floor is a typed answer, not an `Option`.** `None` cannot tell "this store has no
/// time basis at all" from "this window is empty", and a deny rule ("at least 5 failures within 5m")
/// that reads the first as the second produces a false **allow**. So the verdict path reads
/// [`Store::time_window`], which names all three cases.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum TimeWindow {
    /// The store has no declared time basis, so the question "what is in `[now - T, now]`" has no
    /// answer. A decide must fail closed (`Uncertified`), never treat the window as empty.
    Untimed,
    /// The store is timed and nothing retained falls in the window: genuinely empty, and a rule may
    /// conclude from that - as long as no capacity refusal covers it (
    /// [`Store::window_covers_refused`]).
    Empty,
    /// Oldest retained position inside the window.
    At(i64),
}

/// Why an append did not happen. The history is unchanged in every case
///
#[derive(Clone, PartialEq, Eq, Debug)]
pub enum StoreError {
    /// The declared horizon is full: the event was **not** committed. A decision made
    /// about such a candidate is `Uncertified(HorizonExceeded)`, never a verdict over
    /// a silently shortened history.
    HorizonExceeded { len: usize, horizon: usize },
    /// The event does not match its declared kind (schema typing — the second half
    /// the anti-silent-false defence, see `guard` module header).
    MalformedEvent(String),
    /// The append would take the field pool past its declared byte bound. A refusal, never
    /// growth: a store that silently reallocated its pool would be the unbounded-retention class
    /// gate G26 refuses, and it would break the `predicted == held` identity gate G41 asserts.
    /// The pool and the entry array are unchanged when this comes back.
    FieldPoolExceeded {
        held_bytes: usize,
        cap_bytes: usize,
        need_bytes: usize,
    },
    /// a timed stream received a timestamp at or before its predecessor.** Nothing was
    /// written. Times must be strictly increasing, because a window floor is
    /// found by walking this axis; a stream that goes backwards makes "inside the window" mean
    /// different things to different readers.
    OutOfOrderTime {
        prev: i64,
        got: i64,
        position: usize,
    },
    /// the stream mixed declared and undeclared timestamps.** Either every event says when it
    /// happened, or none does.
    MixedTimeBase { position: usize },
    /// a declared timestamp arrived against a schema that never declared what its numbers mean.
    /// `now - T` is only arithmetic once the unit is known, so this is refused at ingest, not guessed.
    TimeUnitUndeclared { position: usize },
    /// the stamp is implausible for the declared unit (a nanosecond clock feeding a millisecond
    /// schema). Refused rather than normalised: silently dividing a caller's timestamps would quietly
    /// move every window in the policy.
    TimeUnitImplausible {
        unit: crate::value::TimeUnit,
        got: i64,
        limit: i64,
    },
    /// The kind id is too wide for the record's packing ([`MAX_ENTRY_KIND_ID`]): the event was
    /// **not** committed, and the id was **not** truncated. An id that silently lost its high bits
    /// would merge two declared kinds into one carrier, which is the key-identity class gate G22
    /// refuses, so the answer here is a counted refusal ([`Store::kind_id_refusals`]).
    KindIdExceeded { kind: u32, limit: u32 },
    /// **one value carried more content than the declared per-value ceiling**
    /// ([`Caps::max_value_bytes`](crate::admit::Caps::max_value_bytes),
    /// [`Store::with_value_ceiling`]). The event was **not** committed.
    ///
    /// This is a *capacity* refusal, not a typing refusal, and it is recorded as one
    /// ([`Store::capacity_refusals`], [`Store::evidence_high_water`]): the store chose not to hold
    /// this evidence, so a later window that would have covered it is known-incomplete and answers
    /// `Uncertified(Truncated)` — never a count over what happens to have been retained. The
    /// alternative (accepting the value, or dropping it silently) is the amplification this ceiling
    /// exists to refuse: a value priced as one 32 B pool slot while it carries an unbounded string.
    ///
    /// The note names the field index and both byte numbers, never the value's text: refusal prose
    /// is itself an output surface, and an oversized value is exactly the input that would turn a
    /// refusal into a second amplification.
    ValueContentExceeded { field: usize, bytes: usize, limit: usize },
    /// **The decision this append was checked against was made about a different history**
    /// ([`Store::append_checked`]). `decided_at` is the [`Ticket`] taken when the decision was made,
    /// `now` the store's own ticket at the append: a different store id, or a revision that has moved
    /// since (another append, a retention cut), means the verdict was certified over a history this
    /// append would no longer extend. Nothing was written, and no counter moved.
    StaleDecision { decided_at: Ticket, now: Ticket },
}

/// **Which history a decision was made about**: the store's identity ([`Store::store_id`])
/// and its [`Store::revision`], read together. The deployment this serves is one
/// shared history with several evaluators, each owning its own `Monitor`: an evaluator takes a
/// ticket ([`Store::ticket`]) when it decides, and [`Store::append_checked`] refuses the append if
/// the history moved in between — so two evaluators deciding against the same revision cannot both
/// append on the strength of it (the decide-then-append race).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Ticket {
    pub store_id: u64,
    pub revision: u64,
}

/// Outcome of a successful append.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Append {
    pub revision: u64,
    pub pos: u64,
}

/// Bytes one retained [`Entry`] occupies in the store's backing vector (position tag, and one
/// word packing the kind id with that kind's declared arity, and the pool `offset`). The field
/// **payload** is not charged here: it lives in the store's pool and is charged by
/// [`Store::field_pool_reserved_bytes`] from the declared bound. shrank this
/// `size_of::<Entry>()` with an embedded `Event` (40 B) to the slot record; (lever 2) took
/// it from 24 B to 16 B by deriving the length from the kind declaration instead of storing it.
pub const ENTRY_BYTES: usize = core::mem::size_of::<Entry>();

/// Bytes one pool slot holds.
pub const FIELD_POOL_SLOT_BYTES: usize = core::mem::size_of::<Value>();

/// Capacity release, trigger side: a cut shrinks an array's capacity only when that array is holding
/// at least this many times what the store still retains below it.
pub const CAPACITY_RELEASE_TRIGGER: usize = 4;

/// Capacity release, target side: how much slack the shrunk array keeps above the retained length.
/// The gap between the two numbers is the hysteresis - after a release the array sits at
/// [`CAPACITY_RELEASE_SLACK`] x length, so the length has to halve again before another release is
/// worth a copy. A rolling window that drops one event per append never releases at all.
pub const CAPACITY_RELEASE_SLACK: usize = 2;

/// Capacity release, floor: an array is never shrunk below this many elements, whatever the ratios
/// say. A store cut to a handful of events would otherwise pay a reallocation to hold them, and the
/// next append would pay it back.
pub const CAPACITY_RELEASE_MIN: usize = 64;

/// What arity an [`Entry`] records for an event whose kind declares `declared` fields.
///
/// The shipping answer is `declared` — the kind's own arity, which is what makes
/// [`Entry::arity`] a derivation rather than a stored duplicate (lever 2).
///
/// The other arm is gate **G49**'s mutation control, `fault-entry-len-derive`: the entry records
/// [`MAX_FIELDS_PER_KIND`] (the widest kind the schema rules *allow*) instead of the arity
/// schema *declares*. Nothing is missing and nothing is truncated — every entry still has a length,
/// it is just the wrong one — so this is the arm that proves the kernel actually reads
/// derivation: a reader that walked `MAX_FIELDS_PER_KIND` slots would run each event's field slice
/// into the next event's, which changes verdicts, witness positions and the pool bytes G41 pins.
/// `default = []`;.
#[cfg(not(feature = "fault-entry-len-derive"))]
#[inline]
fn recorded_arity(declared: usize) -> usize {
    declared
}

#[cfg(feature = "fault-entry-len-derive")]
#[inline]
fn recorded_arity(_declared: usize) -> usize {
    MAX_FIELDS_PER_KIND
}

/// Default [`Store`] reservation, in entries. It equals `Caps::default().max_horizon`
/// (4 096): the store's capacity is meant to come from a **declared** number, and the growth
/// past it is counted (`Store::regrowths`), not absorbed. A caller that loads against a bigger
/// horizon passes its cap explicitly (`Store::with_reserve(horizon, caps.max_horizon)`), which
/// is what the measurement harnesses do.
pub const DEFAULT_STORE_RESERVE_EVENTS: usize = 4_096;

/// The declared field-pool bound for a store that reserves `reserve_events` entries whose kinds
/// are at most `max_arity` wide: `events x arity x size_of::<Value>()`. Exact, not estimated
/// the same "predict it from the declaration" rule as [`crate::value::kind_index_bytes`]
/// it is what makes gate G41's `predicted == held` assertion a statement about a declaration
/// rather than about what a run happened to need.
pub const fn field_pool_bytes_for(reserve_events: usize, max_arity: usize) -> usize {
    reserve_events * max_arity * FIELD_POOL_SLOT_BYTES
}

/// What a store built by [`Store::new`] / [`Store::with_reserve`] bounds its pool at: every
/// reserved entry at the widest kind the schema rules allow ([`MAX_FIELDS_PER_KIND`]). A caller
/// that knows its kinds' arity declares the tighter number ([`Store::with_pool`],
/// [`Store::with_declared_pool`], `Caps::max_field_pool_bytes` at load) — and the load report
/// publishes whichever it is.
pub const DEFAULT_STORE_FIELD_POOL_BYTES: usize =
    field_pool_bytes_for(DEFAULT_STORE_RESERVE_EVENTS, MAX_FIELDS_PER_KIND);

/// The per-kind width a pool is priced at when the store has been **handed the schema**: the widest
/// kind the schema *declares* ([`Schema::max_declared_arity`]), not the widest the schema *rules*
/// allow ([`MAX_FIELDS_PER_KIND`]).
///
/// Those are the same number only for a schema whose kinds are all 8 wide. For the shape every gate
/// in this repo and the adversarial probes use — kinds 2 fields wide — the rule cap prices the pool at
/// **4x** what the schema can ever write into it: a store reserved for 4 104 entries holds
/// `4 104 x 8 x 32 B = 1 050 624 B` of pool for a schema that can retain at most
/// `4 104 x 2 x 32 B = 262 656 B`. That is why the capacity-release policy below is gated on a
/// reservation that is honest: with a 4x guess baked into the reservation, a store at rest sits
/// exactly on the release trigger, so the first trim it takes is also a shrink it has to undo.
/// [`Store::with_reserve`] may keep the guess — it is never handed a schema — but it is a guess, and
/// [`Store::with_declared_pool`] is the form that does not have to guess.
///
/// `fault-pool-reserve-max-arity` is the mutation control: it restores the rule-cap guess in the
/// declared form. No verdict moves and no append that used to succeed starts failing (the declared
/// cap is still a bound the horizon itself implies), which is exactly why the arms that go red
/// under it are the reservation arms rather than the verdict arms.
#[cfg(not(feature = "fault-pool-reserve-max-arity"))]
pub fn declared_pool_arity(schema: &Schema) -> usize {
    schema.max_declared_arity()
}

#[cfg(feature = "fault-pool-reserve-max-arity")]
pub fn declared_pool_arity(_schema: &Schema) -> usize {
    MAX_FIELDS_PER_KIND
}

/// Default [`Caps::max_value_bytes`](crate::admit::Caps::max_value_bytes): **8 192 B** of retained
/// content per committed value.
///
/// The derivation, in the units the store moves in. A pool slot is [`FIELD_POOL_SLOT_BYTES`] = 32 B,
/// and the pool cap bounds *slots*; the per-value ceiling is what bounds the content inside a slot,
/// so the two declared numbers together are the whole bound on retained evidence:
/// `pool_cap_bytes / 32 x max_value_bytes` bytes of string, plus the slots themselves
/// ([`Store::charged_ceiling_bytes`] publishes that product rather than leaving a reader to do the
/// arithmetic). At the default pool bound (1 MiB = 32 768 slots) the ceiling says the store can hold
/// at most 256 MiB of value content; a caller that means something smaller declares it, and the
/// report shows held content beside the ceiling it is entitled to hold.
///
/// 8 192 is not a magic width: it is the same figure as
/// [`DEFAULT_MAX_DENIAL_PAYLOAD_BYTES`](crate::admit::DEFAULT_MAX_DENIAL_PAYLOAD_BYTES) — the engine
/// is not willing to *hand back* more text in one denial than it is willing to *retain* in one
/// value, so a value can never be so wide that the disclosure of a rule about it is capped while
/// the retained evidence behind that rule is not.
pub const DEFAULT_MAX_VALUE_BYTES: usize = 8_192;

/// One array's share of [`Store::release_slack`]: shrink it when it is holding
/// [`CAPACITY_RELEASE_TRIGGER`] x its length, down to [`CAPACITY_RELEASE_SLACK`] x its length, never
/// below [`CAPACITY_RELEASE_MIN`] elements. Reports what the allocator actually returned (`shrink_to`
/// may round up), so the tally counts bytes given back rather than bytes asked for.
fn release_vec<T>(v: &mut Vec<T>, elem_bytes: usize, releases: &mut u64, released: &mut usize) {
    let before = v.capacity();
    let len = v.len();
    // The trigger, in saturating form: `TRIGGER x len` must not wrap on a huge length.
    if before < (CAPACITY_RELEASE_TRIGGER * len).saturating_add(1) {
        return;
    }
    let target = (CAPACITY_RELEASE_SLACK * len).max(CAPACITY_RELEASE_MIN).min(before);
    if target >= before {
        return;
    }
    v.shrink_to(target);
    let after = v.capacity();
    if after < before {
        *releases += 1;
        *released += (before - after) * elem_bytes;
    }
}

/// Append-only history. `entries` is never rewritten in place: `append` pushes,
/// `truncate_front` is a *declared retention mutation* that bumps the revision
/// records what it dropped.
#[derive(Clone, Debug)]
pub struct Store {
    entries: Vec<Entry>,
    /// The field values of every retained event, in append order, one `[offset, offset+len)`
    /// slice per entry. Bounded and reserved: see [`Store::with_pool`].
    pool: Vec<Value>,
    horizon: usize,
    revision: u64,
    /// Events removed by retention (absolute positions below `first_pos`).
    dropped: u64,
    next_pos: u64,
    /// How many entries the backing vector was **reserved** for at construction, derived
    /// a declared number (`Store::with_reserve`, [`DEFAULT_STORE_RESERVE_EVENTS]) — never
    /// what a run happened to need.
    reserve_events: usize,
    /// The declared field-pool bound in bytes ([`Store::with_pool`],
    /// [`DEFAULT_STORE_FIELD_POOL_BYTES]). Rounded down to a whole slot, because a slot is
    /// unit the pool moves in; the rounded number is what is published, not the request.
    pool_cap_bytes: usize,
    /// The **declared reservation** for the pool, in bytes: what [`Store::with_pool`] (or
    /// [`Store::with_reserve_arity`]) allocated up front, which is `min(reserve x arity, cap)`
    /// rounded to whole slots. Beside it sits [`Store::field_pool_reserved_bytes`] — what
    /// vector actually holds — and the two are equal by construction (gate G41's raw-byte
    /// triple). `pool_reserve_arity` is the arity the reservation was sized.
    pool_reserve_bytes: usize,
    pool_reserve_arity: usize,
    /// Counted fallback: reallocations of the field pool past its declared
    /// reservation. The pool's **cap** is what a refusal enforces; its **reservation** is what
    /// was allocated up front, and a store whose horizon exceeds its entry reservation grows its
    /// pool the way it grows its entry array — counted, never absorbed.
    pool_regrowths: usize,
    /// Counted fallback: reallocations of the entry vector past the declared reserve.
    /// A store that outgrows its reservation is not an error — it is the published slow path,
    /// the same role `Report::arena_fallbacks` plays for the replay arena.
    regrowths: usize,
    /// Events copied into the store by [`Store::append`] (the `&Event` form). The zero-copy
    /// form is [`Store::append_owned`]; the ratio between these two counters is what tells
    /// caller whether it is paying for a clone per event.
    event_clones: u64,
    /// Appends that went through an **owned [`Event`]** rather than through the pool API
    /// ([`Store::append_fields`] / [`Store::append_named`]). Such a caller allocated its own
    /// `Vec<Value>` before the store saw it: the store charges nothing for it, and publishing
    /// the count is what keeps the "0.000 allocations per event" claim scoped to the API that
    /// earns it instead of becoming a claim about somebody else's heap.
    compat_appends: u64,
    /// Cumulative pool slots ever written (retention does not subtract: this is the tally
    /// work, [`Store::field_pool_len`] is the level).
    pool_appended: u64,
    /// Values returned to the pool by retention.
    pool_reclaimed: u64,
    /// Bytes of array capacity handed back to the allocator by a retention cut, summed over every
    /// cut. The twin of [`Store::capacity_retained_bytes`], which is what a store is paying for at
    /// this moment: this is what the cuts have given back. Maintained at the release site in
    /// [`Store::truncate_front`], never reconstructed by a walk, and graded against before/after
    /// snapshots of the walk by `tests/fault_cut_holds_capacity`.
    capacity_released_bytes: u64,
    /// How many arrays (entry array, time axis, field pool) a cut shrank. Cumulative.
    capacity_releases: u64,
    /// High-water mark of `pool.len()`, in values — peak beside the cumulative counters.
    pool_peak_values: usize,
    /// The retained events' **content** in bytes, maintained on every path that changes what the
    /// store holds: [`Store::append_timed_fields`], [`Store::append_named`] (the two paths that
    /// write pool values) and [`Store::truncate_front`] (the only path that removes them, and the
    /// one every retention cut goes through — `truncate_to`, `truncate_older_than`). Refusals
    /// (`FieldPoolExceeded`, `HorizonExceeded`, `KindIdExceeded`, the time-basis gate) return
    /// before any write, so they change nothing and add nothing. It is the O(1) twin of
    /// [`Store::approx_bytes`], which is a full walk: publishing that walk per commit made the
    /// commit path O(retained store), so the tally lives where the work already happens.
    /// `tests/store_content_tally.rs` grades it against the walk after every mutation of a
    /// structured corpus, and against a mutated `truncate_front` to prove the subtraction is live.
    content_bytes: usize,
    /// The declared ceiling on the retained content of **one** committed value
    /// ([`Caps::max_value_bytes`](crate::admit::Caps::max_value_bytes), [`Store::with_value_ceiling`],
    /// [`DEFAULT_MAX_VALUE_BYTES]). A pool slot is priced at [`FIELD_POOL_SLOT_BYTES`] whatever the
    /// value inside it carries, so without this number the content of a value is bounded by nothing:
    /// a measured shape (512 values of 65 536 B) retained 33 554 432 B of payload charged as
    /// 32 768 B of slots. With it, an oversized value is a typed refusal at the append boundary
    /// ([`StoreError::ValueContentExceeded`]) and the store's *content* stays a declared quantity.
    max_value_bytes: usize,
    /// The content the retained values hold, **maintained on the same three mutation paths as
    /// [`Store::content_bytes`]** (the two appends that write pool values, and `truncate_front`, the
    /// only removal). This is the charge half of the pair: [`Store::charged_bytes`] prices retained
    /// evidence in the unit it is actually held in (slots *plus* content), and
    /// [`Store::value_bytes_walk`] is the independent walk it is graded against.
    value_bytes: usize,
    /// High-water mark of [`Store::value_bytes`] — peak beside the level, the rule every other
    /// retained level follows.
    value_bytes_peak: usize,
    /// The widest single retained value this store has held, in content bytes: the number that says
    /// how close the run came to the per-value ceiling (`max_value_bytes` is the ceiling; a level
    /// published beside it is what makes the ceiling's headroom readable).
    value_bytes_max: usize,
    /// Appends refused because one value's content was past [`Store::max_value_bytes`]. Every such
    /// refusal is also a capacity refusal ([`Store::capacity_refusals`]), because the store chose
    /// not to hold the evidence rather than finding it malformed.
    value_refusals: u64,
    /// Appends refused because the pool's declared bound would not hold them.
    pool_refusals: u64,
    /// Appends refused because the kind id does not fit the record's packing
    /// ([`MAX_ENTRY_KIND_ID`]). The history is unchanged when this happens; the counter is how
    /// gate knows the bound is a live mechanism and not a comment.
    kind_refusals: u64,
    /// the timestamps of a TIMED stream, position-aligned with `entries`.** Allocated only
    /// once the stream declares a time, so an undeclared stream pays nothing and its footprint is
    /// exactly what it was before the time axis existed (~8 B per event when timed is the price).
    times: Vec<i64>,
    /// how many entries retention by time has removed (never mixed into a horizon-cut count).
    time_dropped: usize,
    /// The **newest stamp any discard ever reached**: the max over every front cut - a window cut, a
    /// `truncate_to`, a horizon cut, a host's [`Store::truncate_front`] - of the newest entry that cut
    /// removed. The store's retention law is a front cut, so every entry the store ever discarded is
    /// stamped at or below this number, and that is what lets a `within(T)` claim be bounded in **time**:
    /// a window whose floor sits above it lost nothing inside itself (see [`Store::intact_window`], and the
    /// D6 unit table at `eval::availability`).
    ///
    /// Held as a stamp rather than a window width because a caller may cut at any window, at any `now`:
    /// recording the widest window would let a narrow cut license a claim whose window the cut ate.
    /// `i64::MIN` until the first discard. An **untimed** store has no stamp to record, and
    /// [`Store::intact_window`] answers 0 for it: with no basis there is no window to vouch for.
    discard_stamp_ceiling: i64,
    ///  capacity refusals poison the windows they fall.** An over-capacity append is
    /// refused (never evicted - no oldest-first eviction in v1), which is right at the write, but
    /// refused event is then simply *missing from history*, so a later decide under-counts: for a deny
    /// or threshold rule that is a false **allow**. So the store remembers the newest timestamp it
    /// refused for capacity, and any decide whose window covers that stamp is `Uncertified(Truncated)`
    /// until the stamp ages out. O(1): one `Option<i64>` high-water mark.
    capacity_refusals: usize,
    capacity_refused_time: Option<i64>,
    /// Set once this store has taken a declared timestamp. A store cannot mix bases: a half-timed
    /// history leaves the window floor ambiguous, and an ambiguous floor is a wrong verdict waiting
    /// to happen.
    timed: bool,
    /// Out-of-order and mixed-base appends, counted - the earlier mutation control made visible, not implied.
    time_refusals: u64,
    /// ** Which text table the values this store holds came from; [`value::NO_TABLE`] while it holds
    /// no text value.** Recorded, never screened. At append there is no policy in scope, so the store
    /// has no basis to call a table foreign — the judgement belongs to the ask, which has both sides in
    /// hand. One `u32`, updated where the values are already being walked; no per-value
    /// cost beyond the match arm, and nothing here refuses.
    text_table: u32,
    /// The **second** text table seen, or `NO_TABLE` while every text value has come from one table.
    /// A store holding values from two tables is the mixed-pool case (per-worker /
    /// per-connection event construction): it is not repairable by picking one of the two, because the
    /// values already retained were minted by both, so the engine stops answering text questions over
    /// it rather than answering them from aliased ids.
    text_table_second: u32,
    /// the earlier mutation control (`fault-per-event-fields`): the pre-arena shape restored — one
    /// heap block per event, alongside the pool copy. Always empty in a shipped build; its
    /// length is how gate G43 sees the arm rather than trusting that it compiled.
    #[cfg(feature = "fault-per-event-fields")]
    per_event_blocks: Vec<Vec<Value>>,
    /// ** Which store this is.** Minted at construction from [`NEXT_STORE`]; never derived from
    /// content and never re-minted by retention.
    ///
    /// A `Monitor` caches derived state — its carriers — keyed by **rule index**, with no
    /// store in the key. Drive one monitor against store A and then ask it about store B and it answers
    /// from A's history; a measured case returned a `Deny` for a key on an **empty** store B, and the correct
    /// `Allow` only from a fresh monitor. `revision` cannot carry that identity: it restarts at 0 for a
    /// new store, so a fresh store can look exactly like a store the monitor already read, and two
    /// stores can share every revision value. So identity gets its own token, and a cache that depends
    /// on it compares it (the same law the denial witness and `partition`'s key space already apply:
    /// an identity a cache leans on has to be part of the cache's key).
    ///
    /// **A clone keeps the token, deliberately.** Cloning a `Store` copies a history lineage, which is
    /// the property the monitor's carriers actually depend on; two stores minted separately are never
    /// the same token, and that is the misuse the finding describes. An arm in
    /// `tests/fault_store_identity` pins both halves.
    store_id: u64,
}

/// "No store has been bound to this monitor yet." Store tokens start above it.
pub const NO_STORE: u64 = 0;

/// Process-global source of store tokens. `core::sync::atomic` is `no_std`, so minting needs no
/// allocator. The token is an **identity, not a measurement**: it is never compared to a cap, never
/// published as a level, and never means "how much has changed" — that is what [`Store::revision`] is
/// for, and conflating the two is what let the finding stay open.
static NEXT_STORE: core::sync::atomic::AtomicU64 = core::sync::atomic::AtomicU64::new(1);

impl Store {
    /// `horizon` = maximum number of events retained (and thus the maximum lookback
    /// any rule can rely on). Declared at construction, never grown implicitly.
    pub fn new(horizon: usize) -> Self {
        Self::with_reserve(horizon, DEFAULT_STORE_RESERVE_EVENTS)
    }

    /// As [`Store::new`], with the capacity reservation stated explicitly: `reserve_events`
    /// entries are allocated up front, clamped to `horizon` so a reservation can never exceed
    /// what the declared horizon can hold. This is the form a caller uses when it has
    /// `Caps`-derived number to hand (`Caps::max_horizon`), and it is what makes the store's
    /// footprint a declared quantity instead of an amortized-growth accident.
    ///
    /// The field pool is bounded at the widest-legal-kind number for that reservation
    /// ([`DEFAULT_STORE_FIELD_POOL_BYTES`]'s rule): this constructor is never handed a schema, so
    /// the width is the schema *rule* cap, which is a guess about the kinds and is 4x the width of
    /// the 2-field schemas this repo's gates and probes use. A caller holding the schema declares
    /// the width instead ([`Store::with_declared_pool`], or [`Store::with_pool`] with its own byte
    /// number), and [`Store::field_pool_reserve_arity`] publishes whichever one was used.
    pub fn with_reserve(horizon: usize, reserve_events: usize) -> Self {
        let reserve = reserve_events.min(horizon);
        // The bound is what the declared horizon can retain — a store may never hold more events
        // than `horizon`, so a cap derived from anything smaller would refuse appends the horizon
        // permits. The reservation stays the smaller, entry-derived number.
        Self::with_pool(
            horizon,
            reserve,
            field_pool_bytes_for(horizon, MAX_FIELDS_PER_KIND),
        )
    }

    /// The declared form: `reserve_events` entries and `max_field_pool_bytes` of field pool,
    /// both allocated once up front. The pool bound is a **cap**, enforced by refusal
    /// ([`StoreError::FieldPoolExceeded`]), and the reservation is what makes
    /// [`Store::field_pool_reserved_bytes`] equal the declaration instead of a growth history.
    /// The bound is rounded down to a whole slot and the rounded number is what is published.
    pub fn with_pool(horizon: usize, reserve_events: usize, max_field_pool_bytes: usize) -> Self {
        // The earlier policy, unchanged: reserve for the widest kind the schema rules allow.
        Self::with_pool_reserved(horizon, reserve_events, max_field_pool_bytes, MAX_FIELDS_PER_KIND)
    }

    ///  lever 1 — reserve from the schema's declared arity**. Same constructor shape
    /// as [`Store::with_reserve`], but the up-front **reservation** is
    /// [`field_pool_bytes_for`]`(reserve_events, max_arity)` where `max_arity` comes
    /// [`Schema::max_declared_arity`] — a declared number — instead of the schema *rule* cap
    /// [`MAX_FIELDS_PER_KIND`].
    ///
    /// What this does **not** change, deliberately: the pool's **bound** stays
    /// `field_pool_bytes_for(horizon, MAX_FIELDS_PER_KIND)`, so the set of appends that succeed
    /// the set that come back as [`StoreError::FieldPoolExceeded`] are exactly what
    /// [`Store::with_reserve`] would give. Only the number of bytes allocated before the first
    /// append moves, which is why this lever is reservation policy and not layout: nothing a reader
    /// reads, a witness names, or a refusal decides changes. A store that is handed kinds wider
    /// than the arity it was sized from grows its pool the way an under-reserved entry array does
    /// counted ([`Store::field_pool_regrowths`]), never absorbed.
    pub fn with_reserve_arity(horizon: usize, reserve_events: usize, max_arity: usize) -> Self {
        Self::with_pool_reserved(
            horizon,
            reserve_events,
            field_pool_bytes_for(horizon, MAX_FIELDS_PER_KIND),
            max_arity,
        )
    }

    /// The store sized for the schema it was handed: the pool's **cap** and its **reservation** are
    /// both priced from the widest kind the schema declares ([`declared_pool_arity`]) rather than
    /// from the widest kind the schema rules allow, which is what [`Store::with_reserve`] has to
    /// guess when no schema is in hand.
    ///
    /// Why the **cap** may be priced this way here and nowhere else: a pool slot exists only for a
    /// field of a declared kind, so `horizon x max_declared_arity x FIELD_POOL_SLOT_BYTES` is an
    /// exact upper bound on what this store can ever retain — the set of appends that succeed, and
    /// therefore every verdict and every [`StoreError::FieldPoolExceeded`], is what the declared
    /// horizon already decided. What moves is the number of bytes the store pays for before the
    /// first event: `held == live` instead of `held == 4 x live` for a 2-field schema, which is the
    /// difference the capacity release in [`Store::truncate_front`] depends on (a reservation that
    /// is already 4x live sits on the release trigger at rest, so the release would be undoing the
    /// reservation rather than returning memory a cut made slack). Gate:
    /// `tests/fault_cut_holds_capacity`, with `fault-pool-reserve-max-arity` as the control that
    /// puts the 4x guess back.
    pub fn with_declared_pool(horizon: usize, reserve_events: usize, schema: &Schema) -> Self {
        let arity = declared_pool_arity(schema);
        Self::with_pool_reserved(
            horizon,
            reserve_events,
            field_pool_bytes_for(horizon, arity),
            arity,
        )
    }

    fn with_pool_reserved(
        horizon: usize,
        reserve_events: usize,
        max_field_pool_bytes: usize,
        reserve_arity: usize,
    ) -> Self {
        let reserve = reserve_events.min(horizon);
        // A slot is the unit the pool moves in; publishing the rounded number keeps
        // `predicted == held` exact instead of off by a partial slot.
        let mut cap_values = max_field_pool_bytes / FIELD_POOL_SLOT_BYTES;
        // `Entry::offset` is `u32`, so the declaration cannot address a pool bigger than that.
        if cap_values > u32::MAX as usize {
            cap_values = u32::MAX as usize;
        }
        // The arity the reservation is sized at is itself bounded by the schema rule cap: an
        // over-declared arity cannot reserve more than the widest legal kind would, so
        // reservation stays a declared number with a bound rather than an unbounded request.
        let arity = reserve_arity.min(MAX_FIELDS_PER_KIND);
        // The reservation is the declared cap, clamped to what the entry reservation can fill
        // a store reserved for `reserve` entries of the widest legal kind does not need a pool
        // bigger than that up front, even when its horizon (and therefore its cap) is larger.
        let reserve_values = (field_pool_bytes_for(reserve, arity) / FIELD_POOL_SLOT_BYTES).min(cap_values);
        Self {
            entries: Vec::with_capacity(reserve),
            pool: Vec::with_capacity(reserve_values),
            horizon,
            revision: 0,
            dropped: 0,
            next_pos: 0,
            reserve_events: reserve,
            pool_cap_bytes: cap_values * FIELD_POOL_SLOT_BYTES,
            pool_reserve_bytes: reserve_values * FIELD_POOL_SLOT_BYTES,
            pool_reserve_arity: arity,
            pool_regrowths: 0,
            regrowths: 0,
            event_clones: 0,
            compat_appends: 0,
            pool_appended: 0,
            pool_reclaimed: 0,
            capacity_released_bytes: 0,
            capacity_releases: 0,
            pool_peak_values: 0,
            content_bytes: 0,
            max_value_bytes: DEFAULT_MAX_VALUE_BYTES,
            value_bytes: 0,
            value_bytes_peak: 0,
            value_bytes_max: 0,
            value_refusals: 0,
            pool_refusals: 0,
            kind_refusals: 0,
            times: Vec::new(),
            time_dropped: 0,
            discard_stamp_ceiling: i64::MIN,
            capacity_refusals: 0,
            capacity_refused_time: None,
            timed: false,
            text_table: crate::value::NO_TABLE,
            text_table_second: crate::value::NO_TABLE,
            store_id: {
                let id = NEXT_STORE.fetch_add(1, core::sync::atomic::Ordering::Relaxed);
                // The token is `u64` and the counter starts at 1; wrap is not a thing that happens in
                // a process, and `NO_STORE` must never be handed out, so skip it if it ever comes up.
                if id == NO_STORE { NEXT_STORE.fetch_add(1, core::sync::atomic::Ordering::Relaxed) } else { id }
            },
            time_refusals: 0,
            #[cfg(feature = "fault-per-event-fields")]
            per_event_blocks: Vec::new(),
        }
    }

    /// Declare this store's ceiling on the retained content of one value
    /// ([`Caps::max_value_bytes`](crate::admit::Caps::max_value_bytes)). The constructor defaults it
    /// to [`DEFAULT_MAX_VALUE_BYTES`]; a caller that loads a policy with named caps sets it to the
    /// number the load published, exactly as it passes `max_field_pool_bytes` to
    /// [`Store::with_pool`]. `0` is legal and means "no value may carry content at all": every
    /// `Entity` / `UninternedText` append is refused, which is the arm a gate runs to show the
    /// refusal is live rather than a comment.
    #[must_use]
    pub fn with_value_ceiling(mut self, max_value_bytes: usize) -> Self {
        self.max_value_bytes = max_value_bytes;
        self
    }

    /// The declared per-value content ceiling this store enforces.
    pub fn max_value_bytes(&self) -> usize {
        self.max_value_bytes
    }

    /// Refuse an append whose value content crosses the declared per-value ceiling, **before**
    /// anything is written, so the history is exactly what it was. Returning the offending field
    /// index lets the refusal name a position rather than the text (refusal prose is an output
    /// surface; echoing an oversized value back is a second amplification).
    fn check_value_content(&mut self, fields: &[Value], time: i64) -> Result<(), StoreError> {
        self.check_value_content_iter(fields.iter().map(Some), time)
    }

    /// The same boundary check over whichever values the route in hand is about to write: the pooled
    /// form hands a slice, the named form hands the picked pairs. One mechanism, so the two append
    /// routes cannot drift in what they accept (the rule `Schema::check_fields` follows for the same
    /// reason).
    fn check_value_content_iter<'a>(
        &mut self,
        values: impl Iterator<Item = Option<&'a Value>>,
        time: i64,
    ) -> Result<(), StoreError> {
        #[cfg(feature = "fault-uncapped-value-content")]
        if true {
            // Mutation control for `tests/fault_value_content_uncapped`: the earlier shape
            // restored — a value is priced as one pool slot whatever it carries, and nothing bounds
            // the string inside it. Nothing else moves, so the gate that claims the ceiling is a
            // live mechanism can be shown actually looking at it.
            return Ok(());
        }
        for (i, v) in values.enumerate() {
            let Some(v) = v else { continue };
            let bytes = value_retained_bytes(v);
            if bytes > self.max_value_bytes {
                self.value_refusals += 1;
                // A capacity refusal, so the evidence the store declined to hold poisons the windows
                // that would have covered it: a later `within(T)` ask over that moment answers
                // `Uncertified(Truncated)` instead of counting a history with a hole in it.
                #[cfg(not(feature = "fault-capacity-retention-absorbs-refusal"))]
                {
                    self.note_capacity_refusal(time);
                }
                return Err(StoreError::ValueContentExceeded {
                    field: i,
                    bytes,
                    limit: self.max_value_bytes,
                });
            }
        }
        Ok(())
    }

    /// Content held by retained values (a level, maintained: [`Store::value_bytes_walk`] is the
    /// independent computation of the same quantity).
    pub fn value_bytes(&self) -> usize {
        self.value_bytes
    }

    /// High-water mark of [`Store::value_bytes`].
    pub fn value_bytes_peak(&self) -> usize {
        self.value_bytes_peak
    }

    /// The widest retained value this store has held, in content bytes.
    pub fn value_bytes_max(&self) -> usize {
        self.value_bytes_max
    }

    /// Appends refused for value content ([`StoreError::ValueContentExceeded`]).
    pub fn value_content_refusals(&self) -> u64 {
        self.value_refusals
    }

    /// What retained evidence **costs** in the unit it is held in: the pool slots it occupies plus
    /// the content those values carry. Published (`Report::store_charged_bytes`) beside
    /// [`Store::content_bytes`] so `charged < held` — the amplification measured at
    /// 1 025x — is a red signal in the report instead of an invisible property of the input.
    pub fn charged_bytes(&self) -> usize {
        self.field_pool_bytes() + self.value_bytes
    }

    /// The most this store is **entitled** to hold, from the two declared numbers: the pool bound
    /// itself, plus the per-value ceiling times the number of slots that bound can address. Nothing
    /// a caller hands over can make retained content exceed this, because every slot is refused at
    /// the per-value ceiling and the slot count is refused at the pool bound.
    pub fn charged_ceiling_bytes(&self) -> usize {
        self.pool_cap_bytes
            .saturating_add(
                self.max_value_bytes
                    .saturating_mul(self.pool_cap_bytes / FIELD_POOL_SLOT_BYTES),
            )
    }

    /// The independent walk of [`Store::value_bytes`]: charges nothing, reads the same
    /// [`value_retained_bytes`] formula over the retained pool. `tests/fault_value_content_uncapped`
    /// grades the maintained level against this after every mutation route, the way
    /// `tests/store_content_tally` grades [`Store::content_bytes`].
    pub fn value_bytes_walk(&self) -> usize {
        #[cfg(feature = "fault-walk-sees-only-slot-cost")]
        // Mutation control for `tests/fault_value_content_uncapped`: the walk before the content cap,
        // which priced a value as its slot and never looked inside it. With this on, the walk agrees
        // with the *pool* charge and disagrees with the content level, which is exactly the state the
        // differential arm exists to catch.
        return self
            .entries
            .iter()
            .map(|e| FIELD_POOL_SLOT_BYTES * e.arity())
            .sum();
        #[cfg(not(feature = "fault-walk-sees-only-slot-cost"))]
        self.entries.iter().map(|e| self.record_value_bytes(e)).sum()
    }

    /// Capacity of the backing vector, in entries.
    pub fn entries_capacity(&self) -> usize {
        self.entries.capacity()
    }

    /// The declared reservation, in entries.
    pub fn reserve_events(&self) -> usize {
        self.reserve_events
    }

    /// Reallocations of the field pool past its declared reservation (published slow path).
    pub fn field_pool_regrowths(&self) -> usize {
        self.pool_regrowths
    }

    /// Reallocations past the declared reservation (published slow path).
    pub fn regrowths(&self) -> usize {
        self.regrowths
    }

    /// Events cloned into the store by the `&Event` form of append.
    pub fn event_clones(&self) -> u64 {
        self.event_clones
    }

    /// Appends that came through an owned [`Event`] (the earlier ingest API). The caller paid
    /// field vector for each; the store charges them to the caller and publishes the count so
    /// the pool's allocation identity is read against the right API.
    pub fn compat_appends(&self) -> u64 {
        self.compat_appends
    }

    /// Bytes the store reserves for the **entry array**: capacity x [`ENTRY_BYTES`]. Predicted
    /// from the declaration (`min(reserve_events, horizon)` x ENTRY_BYTES), measured
    /// `capacity()`, held as what the vector actually allocates — the three are the same number
    /// by construction, and gate G41 asserts the ratio 1.000 rather than trusting it.
    pub fn entries_reserved_bytes(&self) -> usize {
        self.entries.capacity() * ENTRY_BYTES
    }

    /// The declared field-pool bound, in bytes (whole slots; see [`Store::with_pool`]).
    pub fn field_pool_cap_bytes(&self) -> usize {
        self.pool_cap_bytes
    }

    /// The **declared reservation** for the pool, in bytes: `min(reserve x arity, cap)` rounded
    /// whole slots — the bytes allocated before the first append. Held beside
    /// [`Store::field_pool_reserved_bytes`] (what the vector holds)
    /// [`Store::field_pool_bytes`] (what retained events use), so the three are readable as raw
    /// numbers rather than as a ratio (lever 1).
    pub fn field_pool_reserve_bytes(&self) -> usize {
        self.pool_reserve_bytes
    }

    /// The arity the pool reservation was sized from: [`MAX_FIELDS_PER_KIND`] for
    /// [`Store::with_reserve`] / [`Store::with_pool`] (the schema *rule* cap — a guess, because
    /// neither constructor is handed a schema), [`Store::with_declared_pool`]'s
    /// [`Schema::max_declared_arity`], or the number passed to [`Store::with_reserve_arity`].
    /// Predicted bytes are
    /// [`field_pool_bytes_for`]`(reserve_events(), field_pool_reserve_arity())`, clamped by the cap.
    pub fn field_pool_reserve_arity(&self) -> usize {
        self.pool_reserve_arity
    }

    /// Bytes the pool **holds**: capacity x [`FIELD_POOL_SLOT_BYTES`]. Predicted from
    /// declaration (`field_pool_bytes_for(reserve, arity)` or the caller's own number), held as
    /// what the vector allocates, measured from `capacity()` — G41 asserts all three are equal.
    pub fn field_pool_reserved_bytes(&self) -> usize {
        self.pool.capacity() * FIELD_POOL_SLOT_BYTES
    }

    /// Bytes of pool in use by retained events (`field_pool_len` x slot). A **level**, like
    /// `state_bytes_held`: retention lowers it, appending raises it.
    pub fn field_pool_bytes(&self) -> usize {
        self.pool.len() * FIELD_POOL_SLOT_BYTES
    }

    /// Pool slots in use by retained events.
    pub fn field_pool_len(&self) -> usize {
        self.pool.len()
    }

    /// Cumulative pool slots written since construction (retention does not subtract). Peak
    /// cumulative are published **beside** each other, never instead of each other.
    pub fn field_pool_values_appended(&self) -> u64 {
        self.pool_appended
    }

    /// Values returned to the pool by retention.
    pub fn field_pool_reclaimed_values(&self) -> u64 {
        self.pool_reclaimed
    }

    /// High-water mark of the pool, in values and in bytes.
    pub fn field_pool_peak_values(&self) -> usize {
        self.pool_peak_values
    }

    pub fn field_pool_peak_bytes(&self) -> usize {
        self.pool_peak_values * FIELD_POOL_SLOT_BYTES
    }

    /// Appends refused because the pool's declared bound would not hold them (the refusal that
    /// replaces the growth the old shape absorbed silently).
    pub fn field_pool_refusals(&self) -> u64 {
        self.pool_refusals
    }

    /// Appends refused because the kind id is past [`MAX_ENTRY_KIND_ID`] and would have had to be
    /// truncated to fit the record (lever 2). Zero on every path whose kinds come from
    /// schema within its own ceiling; the counter exists so "the packing is total" is a published
    /// measurement rather than an assertion.
    pub fn kind_id_refusals(&self) -> u64 {
        self.kind_refusals
    }

    /// The field values of one retained entry, borrowed from the pool. `Entry` values are minted
    /// by the store ([`Store::entries`], [`Store::at`]); one fabricated from another store's
    /// numbers is a caller bug and is answered by a slice-index panic, not a silent empty slice,
    /// because "no fields" is a verdict-changing answer.
    pub fn fields(&self, e: &Entry) -> &[Value] {
        let start = e.offset as usize;
        &self.pool[start..start + e.arity()]
    }

    /// The same event as a borrowed view ([`EventRef`]): kind id plus its field slice. This is
    /// the reader seam — every kernel reader that used to take `&Event` takes this.
    pub fn entry_ref<'a>(&'a self, e: &Entry) -> EventRef<'a> {
        EventRef {
            kind: e.kind(),
            fields: self.fields(e),
        }
    }

    pub fn horizon(&self) -> usize {
        self.horizon
    }

    /// Monotonic revision **within this store**. Appends and truncations both bump it; anything
    /// caching derived state must compare it (: retention invalidates maintained
    /// state, it does not silently re-derive it).
    ///
    /// It is a measurement of change, not an identity. It restarts at 0, so it cannot tell one store
    /// from another — that is [`Store::store_id`], and a monitor needs both: the id to know the history
    /// its carriers came from is the history it is being asked about, the revision to know how far that
    /// history has moved.
    pub fn revision(&self) -> u64 {
        self.revision
    }

    /// **Which store this is** — the token a `Monitor` keys its cached carriers against, or the reason
    /// it refuses to use them. Minted at construction; retention, trimming and a clone leave it alone,
    /// and a store minted separately never repeats it. Refusal site:
    /// `UncertifiedWhy::StoreIdentity`.
    pub fn store_id(&self) -> u64 {
        self.store_id
    }

    /// Number of events currently retained.
    pub fn len(&self) -> usize {
        self.entries.len()
    }

    /// ** Which text table this store's text values were minted by**, or [`value::NO_TABLE`] while it
    /// holds none. Recorded at append, never screened there: at append the policy is not in scope, so
    /// there is nothing to call a table foreign *relative to*. The ask has both sides, and that is where
    /// the answer lives (`UncertifiedWhy::TextTableIdentity`).
    pub fn text_table(&self) -> u32 {
        self.text_table
    }

    /// The **second** text table seen among the retained values, or `NO_TABLE`. Non-zero means this
    /// store's text values were minted by more than one table — the per-worker / per-connection pool
    /// case the finding names. Nothing can repair it after the fact: the retained values were minted
    /// by both.
    pub fn text_table_second(&self) -> u32 {
        self.text_table_second
    }

    /// Record which table an appended text value came from. O(1) per value, inside the walk that is
    /// already copying it into the pool; it refuses nothing and degrades nothing.
    fn note_text_table(&mut self, v: &Value) {
        // `fault-symbol-table-ignored` restores the cross-table alias as measured: the store notices nothing.
        #[cfg(feature = "fault-symbol-table-ignored")]
        let _ = v;
        #[cfg(not(feature = "fault-symbol-table-ignored"))]
        if let Value::Text(s) = v {
            let t = s.table();
            if self.text_table == crate::value::NO_TABLE {
                self.text_table = t;
            } else if self.text_table != t && self.text_table_second == crate::value::NO_TABLE {
                self.text_table_second = t;
            }
        }
    }

    pub fn is_empty(&self) -> bool {
        self.entries.is_empty()
    }

    /// Events dropped by retention so far. Non-zero means the history the rules were
    /// written against is no longer fully available.
    pub fn dropped(&self) -> u64 {
        self.dropped
    }

    /// Absolute position of the oldest retained event.
    pub fn first_pos(&self) -> u64 {
        self.next_pos - self.entries.len() as u64
    }

    pub fn next_pos(&self) -> u64 {
        self.next_pos
    }

    pub fn entries(&self) -> &[Entry] {
        &self.entries
    }

    /// Event at an absolute position, if still retained — as a borrowed view, since the change there is
    /// no `Event` object sitting inside the store to hand out a reference to.
    pub fn at(&self, pos: u64) -> Option<EventRef<'_>> {
        let first = self.first_pos();
        if pos < first {
            return None;
        }
        self.entries
            .get((pos - first) as usize)
            .map(|e| self.entry_ref(e))
    }

    /// Append, type-checked against the schema. Rejected if the horizon is full. The event is
    /// **cloned** into the store; the clone is counted ([`Store::event_clones`]) so a caller can
    /// see that it is paying for one. Since the clone is of the field *values*, into
    /// pool: no field vector is allocated on the way in — but a caller that built an `Event`
    /// allocated one itself, and that is what [`Store::compat_appends`] is for.
    pub fn append(&mut self, schema: &Schema, event: &Event) -> Result<Append, StoreError> {
        self.event_clones += 1;
        self.append_owned(schema, event.clone())
    }

    /// This store's current [`Ticket`]: its id and revision, read together.
    pub fn ticket(&self) -> Ticket {
        Ticket { store_id: self.store_id, revision: self.revision }
    }

    /// [`Store::append`], conditional on `ticket` still naming this store's current history. When the
    /// store id or the revision differs, the append is refused with [`StoreError::StaleDecision`] and
    /// the store is left exactly as it was (no entry, no counter); otherwise this **is** `append`.
    pub fn append_checked(
        &mut self,
        schema: &Schema,
        event: &Event,
        ticket: Ticket,
    ) -> Result<Append, StoreError> {
        let now = self.ticket();
        if now != ticket {
            return Err(StoreError::StaleDecision { decided_at: ticket, now });
        }
        self.append(schema, event)
    }

    /// Append by **value**: the event moves in, so a caller that already built one pays
    /// for the vector it built and nothing more. Since the field values are copied into
    /// pool and the caller's vector is dropped, which is why the ingest hot path uses
    /// [`Store::append_fields`] instead: this form exists for callers that have an `Event`,
    /// every call is counted ([`Store::compat_appends`]).
    pub fn append_owned(&mut self, schema: &Schema, event: Event) -> Result<Append, StoreError> {
        #[cfg(feature = "fault-clone-ingest")]
        // G41's mutation control: the earlier shape restored — the event is copied, so
        // caller's move becomes another clone. Nothing else changes, which is the point:
        // verdicts stay identical and only the allocation shape moves, so a gate that claims
        // "the move path does not clone" can be shown actually looking at it.
        let event = {
            self.event_clones += 1;
            event.clone()
        };
        self.compat_appends += 1;
        // The values are copied into the pool and the caller's vector is released when `event`
        // goes out of scope here; the store keeps no copy of the vector itself.
        self.append_timed_fields(schema, event.kind, &event.fields, event.time)
    }

    /// the ingest entry point.** The field values are written **into the pool** — no
    /// `Vec<Value>` exists per event at any point on this path. Typing, horizon and pool-bound
    /// checks all run before anything is written, so a refusal leaves the history exactly as it
    /// was (the same rule [`StoreError::HorizonExceeded`] has always followed).
    pub fn append_fields(
        &mut self,
        schema: &Schema,
        kind: u32,
        fields: &[Value],
    ) -> Result<Append, StoreError> {
        self.append_timed_fields(schema, kind, fields, crate::value::UNDECLARED_TIME)
    }

    /// the time-basis gate, run BEFORE anything is written**, so a refusal leaves the history
    /// exactly as it was - the rule `HorizonExceeded` and `FieldPoolExceeded` already follow.
    fn check_append_time(&mut self, schema: &Schema, time: i64) -> Result<(), StoreError> {
        let declared = time != crate::value::UNDECLARED_TIME;
        // the unit is declared on the schema, and a timestamp without one is refused.** The
        // plausibility band refuses a caller whose clock is in the wrong unit instead of normalising
        // it: silently dividing stamps by 1e6 would move every window in the policy without saying so.
        if declared {
            match schema.time_unit() {
                None => {
                    self.time_refusals += 1;
                    return Err(StoreError::TimeUnitUndeclared {
                        position: self.entries.len(),
                    });
                }
                Some(unit) => {
                    if time > unit.max_plausible() {
                        self.time_refusals += 1;
                        return Err(StoreError::TimeUnitImplausible {
                            unit,
                            got: time,
                            limit: unit.max_plausible(),
                        });
                    }
                }
            }
        }
        if self.timed {
            // Mutation control for `tests/fault_refused_append_state`: the original read of the
            // newest stamp, restored by `fault-refused-first-append-assert` and nothing else. It sits
            // ahead of the `MixedTimeBase` refusal because that is where it was, and the placement is
            // part of the defect: a refusal one call earlier decided whether an unrelated law could
            // even be evaluated. The shipping read below is a pure read, so it costs nothing to hoist
            // the mutant above the two refusals.
            #[cfg(feature = "fault-refused-first-append-assert")]
            let prev = {
                let committed = *self
                    .times
                    .last()
                    .expect("a timed store holds at least one timestamp"); // panic-ok: the assert the fix removed, compiled only under this fault feature — `tests/fault_refused_append_state` goes red on it, which is the whole point: the exemption's reason ("invariant set by check_append_time") named an invariant a refusal path broke, and G16's grep cannot see a false reason, only a missing one
                Some(self.capacity_refused_time.map_or(committed, |r| r.max(committed)))
            };
            if !declared {
                self.time_refusals += 1;
                return Err(StoreError::MixedTimeBase {
                    position: self.entries.len(),
                });
            }
            // **A refused stamp still proves time passed**, so it participates in
            // ordering law: an append stamped at or below the newest stamp we have *seen* - committed
            // or refused - is out of order. Without this, a burst that filled the horizon could be
            // followed by an older event that slipped in and made the window floor wrong.
            //
            // The newest seen stamp is read, not `expect`ed. A timed store can legitimately have no
            // committed timestamp yet: the append that carried the first one may itself have been
            // refused (`FieldPoolExceeded`, `MalformedEvent`, `KindIdExceeded`, and now
            // `ValueContentExceeded` all run after this gate sets `timed`). The earlier code asserted
            // `times.last()` was present there and **panicked** — a crash reachable from hostile input
            // (one oversized first event) on a path whose whole discipline is a typed refusal. When
            // nothing is committed, the capacity-refusal high-water is the newest stamp seen; when
            // even that is absent, no stamp has been seen at all, so there is no order to violate yet.
            #[cfg(not(feature = "fault-refused-first-append-assert"))]
            let prev = match (self.times.last().copied(), self.capacity_refused_time) {
                (Some(c), Some(r)) => Some(c.max(r)),
                (Some(c), None) => Some(c),
                (None, Some(r)) => Some(r),
                (None, None) => None,
            };
            if let Some(prev) = prev {
                if time <= prev {
                    self.time_refusals += 1;
                    return Err(StoreError::OutOfOrderTime {
                        prev,
                        got: time,
                    position: self.entries.len(),
                });
                }
            }
        } else if declared {
            if !self.entries.is_empty() {
                self.time_refusals += 1;
                return Err(StoreError::MixedTimeBase {
                    position: self.entries.len(),
                });
            }
            self.timed = true;
        }
        Ok(())
    }

    /// the timed ingest entry point.**
    pub fn append_timed_fields(
        &mut self,
        schema: &Schema,
        kind: u32,
        fields: &[Value],
        time: i64,
    ) -> Result<Append, StoreError> {
        self.check_append_time(schema, time)?;
        schema
            .check_fields(kind, fields)
            .map_err(StoreError::MalformedEvent)?;
        self.check_value_content(fields, time)?;
        if kind > MAX_ENTRY_KIND_ID {
            // The packing cannot hold this id, so the append is refused rather than recorded with
            // truncated kind: two declared kinds becoming one is the identity class G22 refuses.
            self.kind_refusals += 1;
            return Err(StoreError::KindIdExceeded { kind, limit: MAX_ENTRY_KIND_ID });
        }
                    if self.entries.len() + 1 > self.horizon {
            self.note_capacity_refusal(time);
            return Err(StoreError::HorizonExceeded {
                len: self.entries.len(),
                horizon: self.horizon,
            });
        }
        let need = fields.len() * FIELD_POOL_SLOT_BYTES;
        if self.field_pool_bytes() + need > self.pool_cap_bytes {
            // Refusal, not growth. The pool and the entry array are untouched by the time this
            // returns, and the counter is how the gate knows the cap is a live mechanism.
            self.pool_refusals += 1;
            self.note_capacity_refusal(time);
            return Err(StoreError::FieldPoolExceeded {
                held_bytes: self.field_pool_bytes(),
                cap_bytes: self.pool_cap_bytes,
                need_bytes: need,
            });
        }
        let pos = self.next_pos;
        let offset = self.pool.len() as u32;
        let pool_cap_before = self.pool.capacity();
        for v in fields {
            self.pool.push(v.clone());
            self.note_text_table(v);
        }
        if self.pool.capacity() != pool_cap_before {
            // The pool grew past its reservation (still inside its declared cap): published.
            self.pool_regrowths += 1;
        }
        #[cfg(feature = "fault-per-event-fields")]
        {
            // the earlier mutation control: the pre-arena shape restored. One `Vec<Value>` per event,
            // kept next to the pool copy, i.e. the per-event heap block the pool exists
            // remove. Semantics are untouched — the engine reads the pool either way — so
            // only thing this can change is the allocation identity, which is what G41 / G43 look
            // at, and `per_event_field_blocks()` publishes that it really compiled.
            self.per_event_blocks.push(fields.to_vec());
        }
        self.pool_appended += fields.len() as u64;
        if self.pool.len() > self.pool_peak_values {
            self.pool_peak_values = self.pool.len();
        }
        let cap_before = self.entries.capacity();
        if self.timed {
            self.times.push(time);
        }
        self.entries.push(Entry {
            pos,
            kind_arity: pack_kind_arity(kind, recorded_arity(fields.len()) as u32),
            offset,
        });
        {
            // Content tally, path 1 of 3 (append). Read back through `Entry::fields` so the tally
            // and [`Store::approx_bytes`] run the same formula over the same slice — an arity the
            // entry records differently (the `fault-entry-len-derive` arm) moves both together.
            let (written, added, widest) = {
                // The record this call just pushed, addressed by index. The append path is an input
                // path, so it carries no option-expecting call here (G16); the index is a fact this
                // function established one line above, and reading through the record — not through
                // the caller's slice — is what keeps the tallies and the walks on one formula.
                let e = &self.entries[self.entries.len() - 1];
                let (added, widest) = self.record_values(e);
                (self.content_of(e, added), added, widest)
            };
            self.content_bytes += written;
            self.note_value_bytes(added, widest);
        }
        if self.entries.capacity() != cap_before {
            // The vector grew past the declared reservation: published, not absorbed.
            self.regrowths += 1;
        }
        self.next_pos += 1;
        self.revision += 1;
        Ok(Append { revision: self.revision, pos })
    }

    /// The **named** form of [`Store::append_fields`]: the caller hands `(field name, value)`
    /// pairs in any order and the store resolves them against the declared kind, writing
    /// declared order straight into the pool. This is what replaces
    /// `Schema::build_event_id` + `append_owned` on the hot path: the same name resolution, with
    /// no field vector materialized in between (gate G46 priced that pair at 41 ns and 1.000
    /// allocations per event; this path is measured by gate G41).
    pub fn append_named(
        &mut self,
        schema: &Schema,
        kind: u32,
        given: &[(&str, Value)],
    ) -> Result<Append, StoreError> {
        self.check_append_time(schema, crate::value::UNDECLARED_TIME)?;
        let k = schema.kind(kind).ok_or_else(|| {
            StoreError::MalformedEvent(format!("event kind {kind} is not declared"))
        })?;
        if kind > MAX_ENTRY_KIND_ID {
            self.kind_refusals += 1;
            return Err(StoreError::KindIdExceeded { kind, limit: MAX_ENTRY_KIND_ID });
        }
        let arity = k.fields.len();
        if given.len() != arity {
            return Err(StoreError::MalformedEvent(format!(
                "event of kind `{}` has {} values, kind declares {arity} fields",
                k.name,
                given.len()
            )));
        }
        // Bounded stack array indexed by declared field position (`add_kind` refuses a wider
        // kind than `MAX_FIELDS_PER_KIND`), so name resolution costs no allocation.
        let mut picked: [Option<&Value>; MAX_FIELDS_PER_KIND] = [None; MAX_FIELDS_PER_KIND];
        for (n, v) in given {
            match k.field_index(n) {
                Some(i) => {
                    if picked[i].is_some() {
                        return Err(StoreError::MalformedEvent(format!(
                            "event `{}`: value given twice for declared field `{n}`",
                            k.name
                        )));
                    }
                    picked[i] = Some(v);
                }
                None => {
                    return Err(StoreError::MalformedEvent(format!(
                        "event `{}`: `{n}` is not a declared field of this kind",
                        k.name
                    )));
                }
            }
        }
        // The per-value content ceiling, on the named route too: the pool bound prices slots and this
        // prices what is inside them, so both ingest entry points must refuse the same values.
        self.check_value_content_iter(picked.iter().take(arity).copied(), crate::value::UNDECLARED_TIME)?;
        // Every refusal has to come before anything is written (a limit error leaves the history
        // unchanged), and the write itself has to be allocation-free: the values go **into
        // pool** in declared order, which is the whole point of this entry point.
        let need = arity * FIELD_POOL_SLOT_BYTES;
        if self.field_pool_bytes() + need > self.pool_cap_bytes {
            self.pool_refusals += 1;
            self.note_capacity_refusal(crate::value::UNDECLARED_TIME);
            return Err(StoreError::FieldPoolExceeded {
                held_bytes: self.field_pool_bytes(),
                cap_bytes: self.pool_cap_bytes,
                need_bytes: need,
            });
        }
                    if self.entries.len() + 1 > self.horizon {
            self.note_capacity_refusal(crate::value::UNDECLARED_TIME);
            return Err(StoreError::HorizonExceeded {
                len: self.entries.len(),
                horizon: self.horizon,
            });
        }
        // Sort check, same rule as `append_fields`, before the first push.
        for (i, p) in picked.iter().enumerate().take(arity) {
            let v = p.ok_or_else(|| {
                StoreError::MalformedEvent(format!(
                    "event `{}`: no value given for declared field `{}`",
                    k.name,
                    k.fields[i].name
                ))
            })?;
            if v.sort() != k.fields[i].sort {
                return Err(StoreError::MalformedEvent(format!(
                    "event `{}`.field{i} `{}`: value {v:?} has sort {:?}, field declares {:?}",
                    k.name,
                    k.fields[i].name,
                    v.sort(),
                    k.fields[i].sort
                )));
            }
        }
        let pos = self.next_pos;
        let offset = self.pool.len() as u32;
        let pool_cap_before = self.pool.capacity();
        for p in picked.iter().take(arity) {
            // `p` is `Some` and typed: proved by the loop above, which ran to `arity`.
            if let Some(v) = p {
                self.pool.push((*v).clone());
                self.note_text_table(v);
            }
        }
        #[cfg(feature = "fault-per-event-fields")]
        {
            // Same mutation control as `append_fields`: this path must not be a hole in it.
            let mut owned: Vec<Value> = Vec::with_capacity(arity);
            for p in picked.iter().take(arity) {
                if let Some(v) = p {
                    owned.push((*v).clone());
                }
            }
            self.per_event_blocks.push(owned);
        }
        if self.pool.capacity() != pool_cap_before {
            self.pool_regrowths += 1;
        }
        self.pool_appended += arity as u64;
        if self.pool.len() > self.pool_peak_values {
            self.pool_peak_values = self.pool.len();
        }
        let cap_before = self.entries.capacity();
        self.entries.push(Entry {
            pos,
            kind_arity: pack_kind_arity(kind, recorded_arity(arity) as u32),
            offset,
        });
        {
            // Content tally, path 2 of 3 (named append): same rule as the timed/pooled form, read
            // off the record the store just wrote, not off the caller's `picked` pairs.
            let (written, added, widest) = {
                // The record this call just pushed, addressed by index. The append path is an input
                // path, so it carries no option-expecting call here (G16); the index is a fact this
                // function established one line above, and reading through the record — not through
                // the caller's slice — is what keeps the tallies and the walks on one formula.
                let e = &self.entries[self.entries.len() - 1];
                let (added, widest) = self.record_values(e);
                (self.content_of(e, added), added, widest)
            };
            self.content_bytes += written;
            self.note_value_bytes(added, widest);
        }
        if self.entries.capacity() != cap_before {
            self.regrowths += 1;
        }
        self.next_pos += 1;
        self.revision += 1;
        Ok(Append { revision: self.revision, pos })
    }

    /// The mutation control's counter: how many per-event field vectors
    /// `fault-per-event-fields` arm is holding. Always 0 in a shipped build (the field does not
    /// exist there), which is exactly what gate G43 asserts under the arm.
    #[cfg(feature = "fault-per-event-fields")]
    pub fn per_event_field_blocks(&self) -> usize {
        self.per_event_blocks.len()
    }

    /// Retention: drop the `drop` oldest events. An explicit mutation; bumps
    /// revision and increments `dropped`. Callers holding derived state must treat it
    /// as invalidated. The pool is reclaimed too: the values of dropped events are returned
    /// the free prefix, and the surviving entries' offsets are renumbered in the same pass
    /// (retention is already an `O(entries)` mutation; leaving dropped values reachable would be
    /// a leak with a counter on it instead of a reclaim).
    /// Did this stream declare timestamps at all?
    pub fn is_timed(&self) -> bool {
        self.timed
    }

    /// Out-of-order / mixed-base appends refused.
    pub fn time_refusals(&self) -> u64 {
        self.time_refusals
    }

    /// Bytes held by the time axis (~8 B per event when timed; 0 for an undeclared stream).
    pub fn time_index_bytes(&self) -> usize {
        self.times.capacity() * core::mem::size_of::<i64>()
    }

    /// Bytes the store's three arrays **hold** right now: the entry array, the field pool and the
    /// time index, each measured from live capacity. Every `*_peak` counter says how high one of
    /// them once grew; this says what is being paid for at this moment. A trim lowers `len`, and
    /// only a release lowers this — which is why it is published beside `approx_bytes`, the number
    /// for what the reservation is currently being used for.
    pub fn capacity_retained_bytes(&self) -> usize {
        self.entries_reserved_bytes()
            + self.field_pool_reserved_bytes()
            + self.time_index_bytes()
    }

    /// The timestamp of the retained entry at `index` (0-based within the retained window).
    pub fn time_at(&self, index: usize) -> Option<i64> {
        if self.timed {
            self.times.get(index).copied()
        } else {
            None
        }
    }

    /// The newest retained timestamp - the anchor every "now" comparison starts.
    /// the floor of a time window.** The position of the oldest retained event whose stamp is
    /// at or after `now - window`, by binary search over the time axis - complete because the ingest
    /// law above makes the axis strictly increasing. `None` means nothing retained is in the window
    /// the honest answer is "the window is empty", never "the last N events".
    ///
    /// `now` is the **candidate's** timestamp, not the wall clock, so decisions replay from a trace.
    /// Advancing `now` moves the floor with no appends at all - that is "expiry with no appends". A
    /// monotone cursor can replace the bisect later, since `now` only increases.
    pub fn time_window(&self, now: i64, window: i64) -> TimeWindow {
        if !self.timed {
            return TimeWindow::Untimed;
        }
        match self.floor_index(now, window) {
            Some(i) => TimeWindow::At(self.entries[i].pos as i64),
            None => TimeWindow::Empty,
        }
    }

    /// The position form of [`Store::time_window`]. `None` means **either** `Untimed` **or** `Empty` -
    /// verdict code must use `time_window`, which cannot conflate them; this exists for the store-level
    /// gates and for retention, where an untimed store is a no-op either way.
    pub fn floor_position(&self, now: i64, window: i64) -> Option<i64> {
        match self.time_window(now, window) {
            TimeWindow::At(p) => Some(p),
            _ => None,
        }
    }

    /// The retained-array index of the window floor (the bisect both answers share).
    fn floor_index(&self, now: i64, window: i64) -> Option<usize> {
        if !self.timed {
            return None;
        }
        let target = now.saturating_sub(window.max(0));
        let mut lo = 0usize;
        let mut hi = self.times.len();
        while lo < hi {
            let mid = lo + (hi - lo) / 2;
            if self.times[mid] >= target {
                hi = mid;
            } else {
                lo = mid + 1;
            }
        }
        if lo >= self.times.len() {
            None
        } else {
            Some(lo)
        }
    }

    /// retention by time.** Drop every retained event older than `now - window` and return how
    /// many went. The cut is a front cut, so the entry / field / name / time axes stay aligned (G59's
    /// alignment arm is the control for that). An untimed store answers 0 and changes nothing: without
    /// a declared basis there is no "older than" to act on, which is exactly why.8 exists.
    ///
    /// Counted in [`Self::time_dropped`] so a caller can see memory leaving for time reasons and tell
    /// it apart from a horizon cut. If the whole window is out of range the store empties - and a later
    /// decide must answer "the window is empty", not "the last N events".
    pub fn truncate_older_than(&mut self, now: i64, window: i64) -> usize {
        let keep = match self.floor_index(now, window) {
            Some(i) => i,
            None if self.timed => self.entries.len(),
            None => return 0,
        };
        if keep == 0 {
            return 0;
        }
        self.time_dropped += keep;
        self.truncate_front(keep);
        keep
    }

    /// Entries removed because they aged out of a time window, as distinct from a horizon cut.
    pub fn time_dropped(&self) -> usize {
        self.time_dropped
    }

    /// The newest stamp any discard ever reached (`i64::MIN` before any discard). Every entry the
    /// store removed is stamped at or below it, whichever retention route removed it.
    pub fn newest_discarded(&self) -> i64 {
        self.discard_stamp_ceiling
    }

    /// How wide a window ending at `now` is **provably intact**: `now` minus the newest stamp any
    /// discard ever reached, so every entry the store threw away sits below this window's floor. An ask
    /// whose declared `within(T)` satisfies `T <= intact_window(now)` ranges over content the store can
    /// show it never discarded, and a shortfall in `store.len()` is then not a shortfall of evidence.
    /// Before any discard the answer is `i64::MAX`. A cut that removed something *inside* the window
    /// shrinks the answer to the width that cut left, whatever the cut was called - window tick, count
    /// trim, horizon cut, a host's [`Store::truncate_front`] - which is why one number covers every
    /// retention route, and why an untimed store, which has no stamp to record, answers 0.
    pub fn intact_window(&self, now: i64) -> i64 {
        if !self.timed {
            return 0;
        }
        now.saturating_sub(self.discard_stamp_ceiling)
    }

    /// Records a refusal that was about **capacity** (horizon full / pool full), not about the event
    /// being malformed. Only capacity refusals can hide evidence a later window wants, so only they
    /// move the high-water stamp. An undeclared stream has no stamp to record; there the poisoning is
    /// unreachable, because `within(T)` is a load-time refusal on an untimed store.
    fn note_capacity_refusal(&mut self, time: i64) {
        self.capacity_refusals += 1;
        if time != crate::value::UNDECLARED_TIME {
            self.capacity_refused_time = Some(self.capacity_refused_time.map_or(time, |p| p.max(time)));
        }
    }

    /// Total appends refused for capacity reasons (horizon or field pool). Published so "the trace was
    /// not fully admitted" is a number a gate can read, not a rumour.
    pub fn capacity_refusals(&self) -> usize {
        self.capacity_refusals
    }

    /// The newest timestamp refused for capacity, if any.
    pub fn capacity_refused_time(&self) -> Option<i64> {
        self.capacity_refused_time
    }

    /// **: the mark every window is measured against.** `max(newest committed stamp, newest
    /// stamp refused for capacity)`. Keeping only a single high-water of *refusals* was a fail-open
    /// bug: refusals at 900 then 1500 left the mark at 1500, so a window `[400, 1400]` - which contains
    /// the refused 900 - read as clean and returned a certified verdict.
    ///
    /// The fix is exact rather than conservative: because a candidate stamped below this mark is
    /// refused, every refused stamp is `<= mark <= now`, so "some refused
    /// stamp lies at or after `now - T`" holds exactly when "the mark does", and one number suffices.
    pub fn evidence_high_water(&self) -> Option<i64> {
        let committed = self.times.last().copied();
        match (committed, self.capacity_refused_time) {
            (Some(c), Some(r)) => Some(c.max(r)),
            (Some(c), None) => Some(c),
            (None, r) => r,
        }
    }

    /// A candidate older than any evidence the store has seen (committed **or refused**) cannot be
    /// placed in a window: its `now` predates evidence that exists, so any answer it gets would be an
    /// answer about a history the store has already moved past. Counted.
    pub fn candidate_is_backdated(&self, now: i64) -> bool {
        match self.evidence_high_water() {
            Some(mark) if now < mark => {
                true
            }
            _ => false,
        }
    }

    /// **the earlier fail-closed test at the verdict:** does a window `[now - T, now]` cover a moment
    /// store refused to admit? If so the window's evidence is known-incomplete, and the only honest
    /// answer is `Uncertified(Truncated)` - never a count over what happens to be retained.
    pub fn window_covers_refused(&self, now: i64, window: i64) -> bool {
        match self.capacity_refused_time {
            // Both ends: the stamp must be inside `[now - T, now]`. Checking only the lower bound
            // over-poisons - a candidate from *before* the refused moment would be told its window is
            // incomplete, which is fail-closed but false, and a false Uncertified is still a lie about
            // what the store knows. (Caught by G59's `[1,4]` arm.)
            // `ts <= now` is what makes the two-sided form still correct under the candidate rule:
            // candidate at or above the mark is never below a refused stamp, so the upper bound only
            // excludes refusals that the ordering law already refuses to serve.
            Some(ts) => ts >= now.saturating_sub(window.max(0)) && ts <= now,
            None => false,
        }
    }

    pub fn newest_time(&self) -> Option<i64> {
        self.times.last().copied()
    }

    pub fn truncate_front(&mut self, drop: usize) -> u64 {
        let drop = drop.min(self.entries.len());
        if drop == 0 {
            return self.revision;
        }
        // **The attestation, recorded once, on the route every cut takes.** The newest entry this cut
        // removes is stamped at or above every other entry it removes (the time axis is strictly
        // increasing), so one read extends the ceiling of "what any discard ever reached" - the number
        // `intact_window` is built from. Timed stores only: an untimed store has no stamp, and its
        // `intact_window` answers 0 so no window claim can be certified from it.
        if self.timed {
            let newest_lost = self.times[drop - 1];
            if newest_lost > self.discard_stamp_ceiling {
                self.discard_stamp_ceiling = newest_lost;
            }
        }
        let freed = {
            let last = &self.entries[drop - 1];
            (last.offset + last.arity() as u32) as usize
        };
        // Content tally, path 3 of 3 (removal). Every retention route — `truncate_to`,
        // `truncate_older_than`, a windowed `Monitor::retain_window` cut — lands here, so this is
        // the only subtraction the tally needs. Charged before the drain, while the records and
        // their pool slices still exist; cost is O(dropped), never O(retained).
        let (removed_content, removed_values): (usize, usize) = self
            .entries
            .iter()
            .take(drop)
            .map(|e| {
                let v = self.record_value_bytes(e);
                (self.content_of(e, v), v)
            })
            .fold((0, 0), |(c, v), (dc, dv)| (c + dc, v + dv));
        self.content_bytes -= removed_content;
        // Mutation control for `tests/fault_value_content_uncapped`: the classic leak — a level that is
        // written on the way in and never subtracted on the way out. `fault-value-level-no-decrement`
        // drops this subtraction only, and the differential arm must go red on it.
        #[cfg(not(feature = "fault-value-level-no-decrement"))]
        {
            self.value_bytes -= removed_values;
        }
        self.entries.drain(0..drop);
        if self.timed {
            // Position-aligned with `entries`, so a front cut drops exactly the same prefix here.
            // Misalignment would make a time floor read the wrong event's timestamp.
            self.times.drain(0..drop);
        }
        if freed > 0 {
            self.pool.drain(0..freed);
            for e in self.entries.iter_mut() {
                e.offset -= freed as u32;
            }
            self.pool_reclaimed += freed as u64;
        }
        // ---- capacity release: a cut hands back the arrays it made slack ----
        // The drains above lower `len`; they do not lower what the three vectors are paying for, so a
        // store that once held the horizon keeps paying for the horizon after retention has cut it to
        // a window. Measured at an adversarial shape (`retain 8000 4096`, then a hard `truncate_to(1)`):
        // `pool_len = 2`, content 96 B, **held capacity 1 116 288 B**, RSS unchanged at 3.45 MB.
        // This is the memory half of that finding; the ring/offset restructure that would also make
        // the cut itself O(cut) is a separate decision (parked, it overlaps the store-layout item).
        //
        // The trigger only means what it says over an honest reservation — see
        // [`Store::with_declared_pool`]: a pool reserved at the schema *rule* width is already 4x what
        // a 2-field schema retains, so every cut would look like a release and every append after it a
        // regrowth. Growing back stays the already-published slow path (`regrowths`,
        // `field_pool_regrowths`), counted rather than absorbed, and the counters move exactly when a
        // release bought memory with reallocations.
        //
        // Not a reallocation per tick: see the hysteresis pair on [`CAPACITY_RELEASE_TRIGGER`] and
        // [`CAPACITY_RELEASE_SLACK`].
        #[cfg(not(feature = "fault-capacity-no-release"))]
        self.release_slack();
        self.dropped += drop as u64;
        self.revision += 1;
        self.revision
    }

    /// Retention: keep only the newest `keep` events.
    pub fn truncate_to(&mut self, keep: usize) -> u64 {
        let drop = self.entries.len().saturating_sub(keep);
        self.truncate_front(drop)
    }

    /// Hand back the capacity a cut made slack, under the hysteresis pair documented on
    /// [`CAPACITY_RELEASE_TRIGGER`]. Called only from [`Store::truncate_front`] — the one path that
    /// removes evidence — so appends never pay for it, and the tallies it writes are the ones
    /// [`Store::capacity_released_bytes`] publishes.
    fn release_slack(&mut self) {
        let mut releases = 0u64;
        let mut released = 0usize;
        release_vec(&mut self.entries, ENTRY_BYTES, &mut releases, &mut released);
        if self.timed {
            release_vec(&mut self.times, core::mem::size_of::<i64>(), &mut releases, &mut released);
        }
        release_vec(&mut self.pool, FIELD_POOL_SLOT_BYTES, &mut releases, &mut released);
        self.capacity_releases += releases;
        // The tally update. `fault-capacity-release-unaccounted` runs the release and skips this
        // addition, which is the state the differential arm of `tests/fault_cut_holds_capacity`
        // exists to catch: the memory does come back, and the report stops saying so.
        #[cfg(not(feature = "fault-capacity-release-unaccounted"))]
        {
            self.capacity_released_bytes += released as u64;
        }
        #[cfg(feature = "fault-capacity-release-unaccounted")]
        {
            let _ = released;
        }
    }

    /// Bytes of array capacity handed back by retention, summed over every cut.
    pub fn capacity_released_bytes(&self) -> u64 {
        self.capacity_released_bytes
    }

    /// How many of the three arrays a cut shrank. Cumulative.
    pub fn capacity_releases(&self) -> u64 {
        self.capacity_releases
    }

    /// Approximate retained bytes (report only; the kernel's cap is on *state*,
    /// `admit::reserve`). Charges the pool slots the retained events occupy plus the out-of-line
    /// payload of any `String`-bearing value, which is what a `Value` really retains.
    pub fn approx_bytes(&self) -> usize {
        self.entries.iter().map(|e| self.record_content_bytes(e)).sum()
    }

    /// The retained content in bytes, **maintained rather than walked**: equal to
    /// [`Store::approx_bytes`] at every point a store can be observed, at O(1) to read. This is
    /// the number the run report publishes (`Report::store_content_bytes`); the walk stays for
    /// callers that want the independent computation, and the two are graded against each other
    /// by `tests/store_content_tally.rs`.
    pub fn content_bytes(&self) -> usize {
        self.content_bytes
    }

    /// The one formula both routes use: the pool slots the record occupies plus the out-of-line
    /// payload of the values it holds.
    fn record_content_bytes(&self, e: &Entry) -> usize {
        self.content_of(e, self.record_value_bytes(e))
    }

    /// The content-to-slots part of the same formula, split out so an append that already has the
    /// value total (the [`Store::record_values`] pass) does not walk the fields a second time.
    fn content_of(&self, e: &Entry, value_total: usize) -> usize {
        FIELD_POOL_SLOT_BYTES * e.arity() + value_total
    }

    /// The **content** half of that formula: what the values a record holds retain beside their
    /// slots. Both the maintained [`Store::value_bytes`] level and the [`Store::value_bytes_walk`]
    /// twin run this one function, so the two can only differ in what they visited.
    fn record_value_bytes(&self, e: &Entry) -> usize {
        self.record_values(e).0
    }

    /// One pass over one written record: its content bytes **and** the widest value it holds. They
    /// are charged together because they are read together — the append path needs both, and pricing
    /// them in separate walks would add a pass over every field of every event to feed a number that
    /// only says how close the run came to the ceiling.
    fn record_values(&self, e: &Entry) -> (usize, usize) {
        let mut total = 0usize;
        let mut widest = 0usize;
        for v in self.fields(e) {
            let b = value_retained_bytes(v);
            total += b;
            if b > widest {
                widest = b;
            }
        }
        (total, widest)
    }

    /// Charge one written record into the content level (peak and widest-value included). Called
    /// from the two append routes, the same paths that charge [`Store::content_bytes`]; the numbers
    /// are computed by the read-only helpers above, so the level and
    /// [`Store::value_bytes_walk`] cannot disagree about the formula.
    fn note_value_bytes(&mut self, added: usize, widest: usize) {
        self.value_bytes += added;
        if self.value_bytes > self.value_bytes_peak {
            self.value_bytes_peak = self.value_bytes;
        }
        if widest > self.value_bytes_max {
            self.value_bytes_max = widest;
        }
    }
}

/// Out-of-line bytes a pooled value retains beside its slot.
fn value_retained_bytes(v: &crate::value::Value) -> usize {
    match v {
        crate::value::Value::Entity(s) => s.len() + 8,
        crate::value::Value::Text(_) => 8,
        // A committed value may carry its own text (ruling rule 3 keeps that legal for a `Store`
        // and illegal for a partition *key*): charge it honestly, since the string is retained
        // with the event.
        crate::value::Value::UninternedText(t) => t.bytes(),
        crate::value::Value::Decimal(_) | crate::value::Value::Int(_) => 16,
        crate::value::Value::Bool(_) => 8,
    }
}
