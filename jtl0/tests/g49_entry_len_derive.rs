// Copyright (c) Microsoft Corporation.
// Licensed under the MIT License.

//! **GATE G49 — the entry record's field count is the kind's *declared* arity (lever 2).**
//!
//! # Why this gate exists
//!
//! `Entry` used to be `{ pos: u64, kind: u32, offset: u32, len: u32 }` — **24 B**, 19.4 % of
//! the 123.6 B / event the store charged. `len` was the declared arity of `kind`, a number
//! the kind index already knows
//! [`Schema::check_fields`] refuses an event whose value count differs from `kind.fields.len()`,
//! [`Store::append_named`] takes the count from the declaration itself. Storing it was storing
//! same number twice, once per retained event.
//!
//!  drops the field: the kind id and the declared arity now share one `u32`
//! ([`KIND_ID_BITS`] bits of id, the rest arity), the record is **16 B**, and every reader gets
//! length from the entry itself ([`Entry::arity`]) — the reader seam (`Store::fields`,
//! `Store::entry_ref`, `EventRef`) did not move, and the only kernel sites that changed at all were
//! five `e.kind` reads in `eval.rs`.
//!
//! Three claims, one arm each
//!
//! 1. **the packing and the record size are the declared numbers** — `size_of::<Entry>() == 16`,
//!    schema rule caps fit the packing, and the entry array's reserved bytes are
//!    `capacity x ENTRY_BYTES` printed raw, so `predicted == measured == held` is arithmetic and not
//!    an observation;
//! 2. **the derivation is total for every entry the store can mint** — for every retained entry,
//!    every append form (`append_named`, `append_fields`, `append_owned`) and after retention
//!    renumbered the offsets, `entry.arity()` equals the kind's declared arity and the slice
//!    `store.fields(entry)` is exactly the values that were appended. A reader that took a *wider*
//!    count would read the neighbouring event's slots, and this arm is what sees it: that is exactly
//!    the `fault-entry-len-derive` arm, which records [`MAX_FIELDS_PER_KIND`] instead of
//!    declared arity and reddens this test;
//! 3. **positions are witness identity and the derivation moves none of them** — every append
//!    returns a position, every retained entry carries that same absolute position, `Store::at`
//!    still finds it by position, and `truncate_front` keeps the positions of the survivors exactly
//!    where they were while it renumbers their pool offsets. (The verdict / witness halves of the same
//!    claim are the existing differentials — G1, G19, G27, G34, G39, G41's API pair — which are what
//!    catch a *kernel* reader going wrong; this arm pins the store-level invariant they all rest on.)
//!
//! # Red arm
//!
//! `--features fault-entry-len-derive` (see `Cargo.toml`): the entry records the widest
//! kind the schema rules *allow* rather than the arity the kind *declares*. Nothing is dropped
//! nothing is truncated, so the only thing that can go wrong is the answer — and it does: this
//! binary's derivation arm goes red naming the entry, the arity it recorded and the arity that was
//! declared.

use jtl0::store::{
    Entry, Store, StoreError, ENTRY_BYTES, KIND_ID_BITS, MAX_ENTRY_KIND_ID,
};
use jtl0::value::{Event, Schema, Sort, Value, MAX_FIELDS_PER_KIND};

/// Kinds of arity 1, 2, 3 and 8 (the schema rule cap), so the derivation is exercised at
/// narrowest, at the churn-fixture width, and at the widest legal kind.
fn schema() -> Schema {
    let mut s = Schema::new();
    for arity in [1usize, 2, 3, MAX_FIELDS_PER_KIND] {
        let names: Vec<String> = (0..arity).map(|i| format!("k{arity}f{i}")).collect();
        let fields: Vec<(&str, Sort)> = names.iter().map(|n| (n.as_str(), Sort::Int)).collect();
        s.add_kind(&format!("k{arity}"), &fields)
            .expect("inside MAX_FIELDS_PER_KIND"); // panic-ok: fixture
    }
    s
}

fn kind_id(s: &Schema, arity: usize) -> u32 {
    s.kind_id(&format!("k{arity}")).expect("declared") // panic-ok: fixture
}

/// The values appended to a kind of arity `arity`: distinct per (kind, position) so a reader that
/// walked into the neighbouring event's slots cannot match.
fn values(arity: usize, i: i64) -> Vec<Value> {
    (0..arity).map(|f| Value::Int(i * 100 + f as i64)).collect()
}

#[test]
fn the_record_is_16_bytes_and_the_packing_holds_the_schema_rule_caps() {
    // The compile-time half of the claim: the arity must fit above the kind id, and the record must
    // really be 16 B. A widening here reddens the build, not a run.
    const _: () = {
        assert!(MAX_FIELDS_PER_KIND as u32 <= (u32::MAX >> KIND_ID_BITS));
        assert!(core::mem::size_of::<Entry>() == 16);
    };
    assert_eq!(core::mem::size_of::<Entry>(), 16, "the entry record is not 16 B");
    assert_eq!(ENTRY_BYTES, 16, "ENTRY_BYTES disagrees with size_of::<Entry>()");
    // Every declared kind id the schema can mint inside its own ceiling fits the packing.
    let s = schema();
    for arity in [1usize, 2, 3, MAX_FIELDS_PER_KIND] {
        assert!(kind_id(&s, arity) <= MAX_ENTRY_KIND_ID, "a declared kind id cannot be recorded");
    }
    // The entry array, in raw bytes: predicted from the declaration, held by the vector.
    let horizon = 4_096usize;
    let st = Store::with_reserve_arity(horizon, horizon, s.max_declared_arity());
    let predicted_entries = horizon * ENTRY_BYTES;
    println!(
        "G49 tag=record entry_bytes={} value_bytes={} predicted_entry_array={}B held_entry_array={}B \
         pool_declared={}B pool_held={}B capacity={} kind_id_bits={KIND_ID_BITS} max_kind_id={MAX_ENTRY_KIND_ID}",
        ENTRY_BYTES,
        core::mem::size_of::<Value>(),
        predicted_entries,
        st.entries_reserved_bytes(),
        st.field_pool_reserve_bytes(),
        st.field_pool_reserved_bytes(),
        st.entries_capacity(),
    );
    assert_eq!(st.entries_reserved_bytes(), predicted_entries, "the entry array is not the declaration");
    assert_eq!(st.entries_capacity(), horizon);
    // The packing's own ceiling, published, and the counter that would fire past it. The store's
    // `KindIdExceeded` refusal is a **defensive** bound: `Schema` mints kind ids densely from 0
    // caps them at `Caps::max_event_kinds` (default 1 024, and G41's arm runs 512), so no schema
    // inside its published ceiling can produce an id past `MAX_ENTRY_KIND_ID` = 65 535 — reaching
    // refusal means raising that ceiling past the packing, which needs a schema with 65 537 kinds.
    // What is asserted here is the half that is reachable: every id the schema can mint inside its
    // ceiling is recordable, the counter stays 0 on the append path, and a *malformed* (undeclared)
    // kind id is still refused by the schema check before the store's bound is consulted.
    let mut st = Store::with_reserve_arity(horizon, horizon, s.max_declared_arity());
    let undecared = s.n_kinds() as u32;
    let r = st.append_fields(&s, undecared, &values(1, 7));
    println!(
        "G49 tag=kind_cap limit={MAX_ENTRY_KIND_ID} schema_max_kinds={} declared_ids_ok={} \
         undeclared_id={undecared} err_variant_is_malformed={} store_refusals={} len={} pool_len={}",
        s.max_kinds(),
        (0..s.n_kinds() as u32).all(|k| k <= MAX_ENTRY_KIND_ID),
        matches!(r, Err(StoreError::MalformedEvent(_))),
        st.kind_id_refusals(),
        st.len(),
        st.field_pool_len(),
    );
    assert!(
        matches!(r, Err(StoreError::MalformedEvent(_))),
        "an undeclared kind id must still be refused as malformed, got {r:?}"
    ); // panic-ok: gate assertion
    assert_eq!(st.kind_id_refusals(), 0, "the packing bound fired inside the schema's own ceiling");
    assert_eq!(st.len(), 0, "a refused append changed the history");
    assert_eq!(st.field_pool_len(), 0, "a refused append changed the pool");
}

#[test]
fn every_entrys_field_count_is_the_declared_arity_and_no_reader_sees_a_neighbours_slot() {
    let s = schema();
    let mut store = Store::with_reserve_arity(4_096, 4_096, s.max_declared_arity());
    // Fill through **all three** append forms, in the order (named, fields, owned) x (1,2,3,8).
    let mut expected: Vec<(u32, Vec<Value>)> = Vec::new();
    let mut i = 0i64;
    for arity in [1usize, 2, 3, MAX_FIELDS_PER_KIND] {
        let id = kind_id(&s, arity);
        let vs = values(arity, i);
        let names: Vec<String> = (0..arity).map(|f| format!("k{arity}f{f}")).collect();
        let given: Vec<(&str, Value)> = names
            .iter()
            .enumerate()
            .map(|(f, n)| (n.as_str(), vs[f].clone()))
            .collect();
        store.append_named(&s, id, &given).expect("inside the caps"); // panic-ok: fixture
        expected.push((id, vs.clone()));
        i += 1;

        let vs = values(arity, i);
        store.append_fields(&s, id, &vs).expect("inside the caps"); // panic-ok: fixture
        expected.push((id, vs.clone()));
        i += 1;

        let vs = values(arity, i);
        store
            .append_owned(&s, Event::new(id, vs.clone()))
            .expect("inside the caps"); // panic-ok: fixture
        expected.push((id, vs));
        i += 1;
    }

    // The derivation, entry by entry: the recorded count is the kind's declared arity, and
    // slice the reader gets is exactly what was appended — no neighbour's slot, no short read.
    let mut derived_ok = 0usize;
    let mut wrong = Vec::new();
    for (idx, e) in store.entries().iter().enumerate() {
        let declared = s.kind(e.kind()).expect("declared kind").fields.len(); // panic-ok: gate assertion
        if e.arity() != declared {
            wrong.push(format!("entry {idx} kind {} arity {} declared {declared}", e.kind(), e.arity()));
        }
        if store.fields(e) != expected[idx].1.as_slice() {
            wrong.push(format!(
                "entry {idx} kind {} fields {:?} appended {:?}",
                e.kind(),
                store.fields(e),
                expected[idx].1
            ));
        }
        let r = store.entry_ref(e);
        if r.kind != expected[idx].0 || r.fields != expected[idx].1.as_slice() || r.len() != declared {
            wrong.push(format!("entry {idx}: entry_ref disagrees with the declaration"));
        }
        derived_ok += 1;
    }
    let pool_slots: usize = expected.iter().map(|(_, v)| v.len()).sum();
    println!(
        "G49 tag=derive entries={} kinds=[1,2,3,{MAX_FIELDS_PER_KIND}] arity_ok={derived_ok} \
         mismatches={} pool_len={} pool_expected={} pool_bytes={}B entry_bytes={}B \
         entry_array_held={}B kind_id_refusals={}",
        store.entries().len(),
        wrong.len(),
        store.field_pool_len(),
        pool_slots,
        store.field_pool_bytes(),
        ENTRY_BYTES,
        store.entries_reserved_bytes(),
        store.kind_id_refusals(),
    );
    assert!(wrong.is_empty(), "the derivation is not total: {wrong:?}");
    assert_eq!(derived_ok, expected.len(), "an entry was skipped");
    assert_eq!(store.field_pool_len(), pool_slots, "the pool does not hold the declared slots");

    // Retention: offsets are renumbered, the derivation still holds, and no survivor's field slice
    // picked up a dropped event's values.
    let before: Vec<(u32, Vec<Value>)> = store
        .entries()
        .iter()
        .skip(5)
        .map(|e| (e.kind(), store.fields(e).to_vec()))
        .collect();
    store.truncate_front(5);
    let after: Vec<(u32, Vec<Value>)> = store
        .entries()
        .iter()
        .map(|e| (e.kind(), store.fields(e).to_vec()))
        .collect();
    println!(
        "G49 tag=derive_after_retention survivors={} pool_len={} pool_bytes={}B reclaimed={}",
        store.entries().len(),
        store.field_pool_len(),
        store.field_pool_bytes(),
        store.field_pool_reclaimed_values(),
    );
    assert_eq!(after, before, "retention changed what a surviving entry reads");
    for (idx, e) in store.entries().iter().enumerate() {
        let declared = s.kind(e.kind()).expect("declared kind").fields.len(); // panic-ok: gate assertion
        assert_eq!(e.arity(), declared, "after retention entry {idx} lost the derivation");
        assert_eq!(store.fields(e), before[idx].1.as_slice(), "after retention the slice moved");
    }
}

#[test]
fn positions_are_witness_identity_and_the_derivation_moves_none_of_them() {
    let s = schema();
    let mut store = Store::with_reserve_arity(4_096, 4_096, s.max_declared_arity());
    let mut recorded: Vec<u64> = Vec::new();
    for i in 0..24i64 {
        let arity = [1usize, 2, 3, MAX_FIELDS_PER_KIND][(i % 4) as usize];
        let a = store
            .append_fields(&s, kind_id(&s, arity), &values(arity, i))
            .expect("inside the caps"); // panic-ok: fixture
        recorded.push(a.pos);
    }
    // Every record carries the position its append returned, in order, absolute.
    let positions: Vec<u64> = store.entries().iter().map(|e| e.pos).collect();
    println!(
        "G49 tag=positions appended={} retained={} first_pos={} next_pos={} dropped={} entry_bytes={}",
        recorded.len(),
        positions.len(),
        store.first_pos(),
        store.next_pos(),
        store.dropped(),
        ENTRY_BYTES,
    );
    assert_eq!(positions, recorded, "a retained entry's position is not the position its append returned");
    for (pos, p) in recorded.iter().enumerate() {
        assert_eq!(*p, pos as u64, "fixture assumes dense positions from 0");
        assert!(store.at(*p).is_some(), "position {p} is retained but not findable");
    }
    // Retention drops from the front and moves no survivor's position; the pool slots are reclaimed
    // and the survivors' offsets renumbered, which is the only thing that may move.
    let offsets_before: Vec<u32> = store.entries().iter().map(|e| e.offset).collect();
    let drop = 7usize;
    store.truncate_front(drop);
    let survivors: Vec<(u64, u32)> = store.entries().iter().map(|e| (e.pos, e.offset)).collect();
    let moved = survivors
        .iter()
        .zip(offsets_before[drop..].iter())
        .filter(|(l, ob)| l.1 != **ob)
        .count();
    println!(
        "G49 tag=positions_after_retention retained={} first_pos={} dropped={} offsets_renumbered={}/{}",
        survivors.len(),
        store.first_pos(),
        store.dropped(),
        moved,
        survivors.len(),
    );
    assert_eq!(store.first_pos(), drop as u64, "first_pos is not the absolute oldest retained position");
    for (idx, (pos, off)) in survivors.iter().enumerate() {
        assert_eq!(*pos, recorded[drop + idx], "retention moved position {pos}");
        assert!(store.at(*pos).is_some(), "position {pos} is retained but not findable after retention");
    }
    // And `at(pos)` hands back the same fields the entry does: the position is how a witness names
    // the event, so this identity is what a witness depends on.
    for (pos, _) in survivors.iter() {
        let by_pos = store.at(*pos).expect("findable"); // panic-ok: gate assertion
        let by_entry = store.entry_ref(&store.entries()[(*pos - store.first_pos()) as usize]);
        assert_eq!(by_pos.fields, by_entry.fields, "position {pos} resolved to different fields");
        assert_eq!(by_pos.kind, by_entry.kind, "position {pos} resolved to a different kind");
    }
}
