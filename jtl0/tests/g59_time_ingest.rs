// Copyright (c) Microsoft Corporation.
// Licensed under the MIT License.

//! **GATE G59: events carry a time, a timed stream is strictly increasing, and the mixing of time
//! bases is a typed refusal.**
//!
//! Everything in (floors by time, retention by time, pricing from `max_rate × max_window`, keys
//! expiring as time passes) rests on one fact: the history has a time axis that cannot lie. This file
//! pins that axis before any window rule reads it.
//!
//! The three laws here
//!
//! 1. **A timed stream is strictly increasing.** An append at or before its predecessor is refused
//!    with [`StoreError::OutOfOrderTime`] naming both stamps, the history is left exactly as it was,
//!    and the refusal is counted (`Store::time_refusals`) so a caller cannot discover the ordering
//!    only through a wrong answer later.
//! 2. **A store cannot mix bases.** Declared and undeclared events in one history would make
//!    window floor ambiguous — which is a wrong verdict in waiting, not a wart. Typed refusal
//!    [`StoreError::MixedTimeBase`], counted.
//! 3. **An undeclared stream pays nothing.** The time axis is allocated only once a stream declares
//!    time, so every posture that predates the axis (and every byte pin in G38 / G24 / G45) is untouched: 0 B held.
//!
//! Mutation control for the whole file is the last arm: it asserts the axis stays **position-aligned**
//! across a front cut. A gate that dropped `times` on `truncate_front` would keep every other arm
//! green and make a time floor read the wrong event's stamp — which is the failure mode that matters.

use jtl0::store::{Store, StoreError};
use jtl0::value::{Event, Schema, Sort, TimeUnit, Value};

fn schema() -> Schema {
    let mut s = Schema::new();
    s.add_kind("ev", &[("who", Sort::Int), ("n", Sort::Int)])
        .expect("kind");
    // a timestamp means something only once the schema says what unit it is.
    assert!(s.declare_time_unit(TimeUnit::Millis), "G59 RED: re-declaring the same unit was refused");
    s
}

fn schema_without_unit() -> Schema {
    let mut s = Schema::new();
    s.add_kind("ev", &[("who", Sort::Int), ("n", Sort::Int)])
        .expect("kind");
    s
}

fn ev_at(who: i64, n: i64, time: i64) -> Event {
    Event::at(0, vec![Value::Int(who), Value::Int(n)], time)
}

fn ev_untimed(who: i64, n: i64) -> Event {
    Event::new(0, vec![Value::Int(who), Value::Int(n)])
}

#[test]
fn a_timed_stream_is_strictly_increasing_or_the_append_is_refused() {
    let sch = schema();
    let mut st = Store::new(64);
    for t in [10i64, 11, 12] {
        st.append(&sch, &ev_at(1, 0, t)).expect("increasing time");
    }
    assert!(st.is_timed());
    assert_eq!(st.newest_time(), Some(12));

    // Equal is refused: "strictly" is the word, and a flat stamp makes a window boundary ambiguous.
    let before_len = st.entries().len();
    let equal = st.append(&sch, &ev_at(1, 0, 12));
    // Earlier is refused.
    let back = st.append(&sch, &ev_at(1, 0, 5));

    println!(
        "G59 ordering: equal -> {:?} | earlier -> {:?} | refusals={} len {} -> {}",
        equal.as_ref().err(),
        back.as_ref().err(),
        st.time_refusals(),
        before_len,
        st.entries().len(),
    );
    assert!(matches!(
        equal,
        Err(StoreError::OutOfOrderTime {
            prev: 12,
            got: 12,
            ..
        })
    ));
    assert!(matches!(
        back,
        Err(StoreError::OutOfOrderTime {
            prev: 12,
            got: 5,
            ..
        })
    ));
    assert_eq!(st.time_refusals(), 2, "the refusals must be counted");
    assert_eq!(
        st.entries().len(),
        before_len,
        "G59 RED: a refused append changed the history - refusals must leave the store as it was"
    );
    assert_eq!(st.newest_time(), Some(12));
}

#[test]
fn a_store_cannot_mix_declared_and_undeclared_timestamps() {
    // Undeclared first, then declared: refused at the first declared append.
    let sch = schema();
    let mut legacy_then_timed = Store::new(64);
    legacy_then_timed
        .append(&sch, &ev_untimed(1, 0))
        .expect("undeclared");
    let mixed = legacy_then_timed.append(&sch, &ev_at(1, 0, 7));
    println!("G59 mixed(legacy->timed) -> {:?}", mixed.as_ref().err());
    assert!(matches!(mixed, Err(StoreError::MixedTimeBase { position: 1 })));
    assert_eq!(legacy_then_timed.entries().len(), 1);

    // Timed first, then undeclared: also refused, and for the same reason.
    let mut timed_then_legacy = Store::new(64);
    timed_then_legacy
        .append(&sch, &ev_at(1, 0, 7))
        .expect("declared");
    let back = timed_then_legacy.append(&sch, &ev_untimed(1, 0));
    println!("G59 mixed(timed->legacy) -> {:?}", back.as_ref().err());
    assert!(matches!(back, Err(StoreError::MixedTimeBase { .. })));
    assert_eq!(timed_then_legacy.entries().len(), 1);
    assert_eq!(
        timed_then_legacy.time_refusals() + legacy_then_timed.time_refusals(),
        2,
        "G59 RED: both mixing refusals must be counted"
    );
}

#[test]
fn an_undeclared_stream_pays_nothing_for_the_time_axis() {
    // The migration is free: the posture that predates the axis is byte-for-byte what it was, because
    // the axis is never allocated. This is the arm that keeps the change from moving a pinned byte counter.
    let sch = schema();
    let mut st = Store::new(4_096);
    for i in 0..500i64 {
        st.append(&sch, &ev_untimed(i % 8, i)).expect("legacy append");
    }
    println!(
        "G59 legacy: is_timed={} time_index_bytes={} entries={}",
        st.is_timed(),
        st.time_index_bytes(),
        st.entries().len(),
    );
    assert!(!st.is_timed());
    assert_eq!(st.time_index_bytes(), 0, "G59 RED: an undeclared stream allocated a time axis");
    assert_eq!(st.newest_time(), None);
    assert_eq!(st.time_at(0), None);
    assert_eq!(st.time_refusals(), 0);
}

#[test]
fn the_time_axis_stays_aligned_with_the_entries_it_describes() {
    let sch = schema();
    let mut st = Store::new(128);
    for i in 0..40i64 {
        st.append(&sch, &ev_at(i % 5, i, 1_000 + i)).expect("timed");
    }
    assert_eq!(st.time_at(0), Some(1_000));
    assert_eq!(st.time_at(39), Some(1_039));

    // A front cut must drop the same prefix from BOTH axes. If it dropped only one, a later time
    // floor would read the timestamp of a different event - a wrong verdict, not a wrong number.
    st.truncate_front(11);
    assert_eq!(st.entries().len(), 29);
    assert_eq!(
        st.time_at(0),
        Some(1_011),
        "G59 RED: after truncate_front(11) entry 0 is stamped {:?}, expected 1011 - the time axis \
         and the entry axis are no longer the same history",
        st.time_at(0),
    );
    assert_eq!(st.time_at(28), Some(1_039));
    assert_eq!(st.time_at(29), None, "G59 RED: the time axis is longer than the entries");
    assert_eq!(st.newest_time(), Some(1_039));
    println!(
        "G59 aligned after cut: first={:?} last={:?} bytes={}",
        st.time_at(0),
        st.newest_time(),
        st.time_index_bytes(),
    );
    assert!(st.time_index_bytes() >= 29 * 8, "the axis is ~8 B per retained event");
}

#[test]
fn declared_events_replay_identically_so_now_can_come_from_the_trace() {
    //  takes "now" from the candidate's timestamp, never the wall clock. That is only sound if
    // timed history is replayable: same trace in, same store out, same stamps, same answers.
    let sch = schema();
    let build = || {
        let mut st = Store::new(256);
        for i in 0..64i64 {
            st.append(&sch, &ev_at(i % 7, i, 500 + i * 3)).expect("timed");
        }
        st
    };
    let a = build();
    let b = build();
    assert_eq!(a.entries().len(), b.entries().len());
    assert_eq!(a.newest_time(), b.newest_time());
    for i in 0..a.entries().len() {
        assert_eq!(a.time_at(i), b.time_at(i), "replay diverged at retained index {i}");
    }
    println!(
        "G59 replay: {} events, stamps {}..{:?}, identical across two builds",
        a.entries().len(),
        a.time_at(0).unwrap(),
        a.newest_time(),
    );
}

#[test]
fn a_timed_stream_may_start_at_the_epoch() {
    // The review's fix 1: 0 is a real timestamp. A relative clock that starts at t=0 must get a full
    // time axis, must not be refused as "mixed", and must stay strictly increasing from there.
    let sch = schema();
    let mut st = Store::new(64);
    for t in [0i64, 1, 2, 3] {
        st.append(&sch, &ev_at(1, 0, t))
            .expect("a stream starting at t=0 is timed, not undeclared");
    }
    assert!(st.is_timed(), "G59 RED: a stream starting at t=0 got no time axis");
    assert_eq!(st.time_at(0), Some(0));
    assert_eq!(st.newest_time(), Some(3));
    assert_eq!(st.time_refusals(), 0, "G59 RED: t=0 was treated as the sentinel");
    // Negative times are real too (clocks before a reference instant).
    let mut neg = Store::new(64);
    for t in [-5i64, -4, 0, 1] {
        neg.append(&sch, &ev_at(1, 0, t)).expect("negative stamps");
    }
    assert_eq!(neg.time_at(2), Some(0));
    println!(
        "G59 epoch start: timed={} first={:?} newest={:?} refusals={}",
        st.is_timed(),
        st.time_at(0),
        st.newest_time(),
        st.time_refusals(),
    );
}

#[test]
fn the_sentinel_cannot_be_declared_as_a_timestamp() {
    // `Event::at(i64::MIN)` is the confusion the field used to have, so it is refused; `try_at` is
    // the checked form, and out-of-range stamps (where `now - T` could wrap) are refused too.
    assert!(std::panic::catch_unwind(|| {
        Event::at(0, vec![Value::Int(1), Value::Int(2)], jtl0::value::UNDECLARED_TIME)
    })
    .is_err());
    assert!(Event::try_at(0, vec![Value::Int(1), Value::Int(2)], jtl0::value::UNDECLARED_TIME).is_none());
    assert!(Event::try_at(0, vec![Value::Int(1), Value::Int(2)], i64::MAX).is_none());
    assert!(Event::try_at(0, vec![Value::Int(1), Value::Int(2)], 0).is_some());
    println!("G59 sentinel: Event::at(i64::MIN) panics; try_at refuses i64::MIN and i64::MAX; t=0 is fine");
}

#[test]
fn a_declared_timestamp_requires_the_schema_to_state_its_unit() {
    // `now - T` is only arithmetic once the unit is known, so a stamp arriving at a schema that
    // never declared one is refused at ingest - not assumed to be millis.
    let sch = schema_without_unit();
    let mut st = Store::new(64);
    let e = Event::at(0, vec![Value::Int(1), Value::Int(0)], 1_700_000_000_000);
    let bad = st.append(&sch, &e);
    assert!(
        matches!(bad, Err(StoreError::TimeUnitUndeclared { position: 0 })),
        "G59 RED: a stamp against a unit-less schema was not refused: {bad:?}"
    );
    assert_eq!(st.len(), 0, "G59 RED: a refused append was written anyway");
    assert!(!st.is_timed());
    assert_eq!(st.time_refusals(), 1);
    let mut ok = Store::new(64);
    let mut with = schema();
    assert!(with.declare_time_unit(TimeUnit::Millis));
    assert!(!with.declare_time_unit(TimeUnit::Nanos), "G59 RED: the unit was re-declarable - a history stamped in millis cannot be re-read as nanos");
    ok.append(&with, &e).expect("a declared unit accepts the same stamp");
    println!("G59 unit: unit-less schema refused TimeUnitUndeclared{{position:0}}; refusals={}", st.time_refusals());
}

#[test]
fn a_stamp_in_the_wrong_unit_is_refused_not_rescaled() {
    // A nanosecond clock feeding a millisecond schema is the classic mistake. Silently dividing
    // stamp would move every window in the policy without saying so, so it is refused, and the same
    // stamp is fine under a schema that declared nanos.
    let stamp = 1_700_000_000_000_000_000i64;
    let ms = schema(); // millis
    let mut st = Store::new(64);
    let bad = st.append(&ms, &Event::at(0, vec![Value::Int(1), Value::Int(0)], stamp));
    match bad {
        Err(StoreError::TimeUnitImplausible { unit, got, limit }) => {
            assert_eq!(unit, TimeUnit::Millis);
            assert_eq!(got, stamp);
            assert_eq!(limit, TimeUnit::Millis.max_plausible());
        }
        other => panic!("G59 RED: expected TimeUnitImplausible, got {other:?}"),
    }
    assert_eq!(st.len(), 0, "G59 RED: an implausible stamp was written");
    let mut nanos = Schema::new();
    nanos
        .add_kind("ev", &[("who", Sort::Int), ("n", Sort::Int)])
        .expect("kind");
    nanos.declare_time_unit(TimeUnit::Nanos);
    let mut ok = Store::new(64);
    ok.append(&nanos, &Event::at(0, vec![Value::Int(1), Value::Int(0)], stamp))
        .expect("the same stamp is plausible under nanos");
    println!(
        "G59 unit mismatch: millis limit {} refused got {stamp}; nanos accepted",
        TimeUnit::Millis.max_plausible()
    );
}

#[test]
fn the_time_floor_moves_with_the_candidate_and_no_new_append() {
    // the earlier foundation, at the store level: the floor is found through the time axis, and advancing
    // "now" (the CANDIDATE's stamp) moves it with zero appends. This is expiry with no appends.
    let sch = schema();
    let mut st = Store::new(256);
    for t in 0..100i64 {
        st.append(&sch, &Event::at(0, vec![Value::Int(1), Value::Int(t)], t))
            .expect("timed");
    }
    let len_before = st.len();
    // **The window is `[now - T, now]`, inclusive at both ends** - the same law the position posture
    // follows ("a feed sitting exactly on the floor is IN", G57's floor-boundary arm). On a stream
    // one event per tick that means T+1 ticks are in range, and that is stated here so the reading is
    // pinned rather than inherited by accident from a bisect.
    // Window T=10 ending at now=99 -> in range: stamps 89.=99, floor at the event stamped 89.
    let f = st.floor_position(99, 10).expect("in window");
    let idx = (f - st.first_pos() as i64) as usize;
    assert_eq!(st.time_at(idx), Some(89), "G59 RED: floor {f} is not the event stamped 89 (window is inclusive of now - T)");
    assert_eq!(st.floor_position(98, 10), Some(f - 1), "G59 RED: the floor did not step one tick with the candidate");
    // A later candidate, no appends at all: the floor moves to 140's position, i.e. nothing is in range.
    assert_eq!(st.floor_position(150, 10), None, "G59 RED: an expired window still found evidence");
    assert_eq!(st.floor_position(99, 10), Some(f), "G59 RED: the floor moved without a candidate change");
    // Boundary: an event sitting exactly on the floor is IN the window.
    let g = st.floor_position(100, 10).expect("in window");
    let gi = (g - st.first_pos() as i64) as usize;
    assert_eq!(st.time_at(gi), Some(90), "G59 RED: the floor excluded the event exactly at now - T");
    // One tick further and that boundary event falls out: the floor is exact, not approximate.
    let h = st.floor_position(101, 10).expect("in window");
    let hi = (h - st.first_pos() as i64) as usize;
    assert_eq!(st.time_at(hi), Some(91), "G59 RED: the boundary event at now - T was not dropped one tick later");
    assert_eq!(st.len(), len_before, "G59 RED: floor_position wrote to the store");
    println!("G59 floor: [now-T, now] inclusive; now=99 T=10 -> pos {f} (stamp 89); now=100 -> 90; now=101 -> 91; now=150 -> None; len unchanged {len_before}");
}

#[test]
fn retention_by_time_drops_exactly_the_expired_prefix() {
    // memory leaves at the same floor a decide reads, so "what the policy can see" and "what
    // process holds" cannot drift. The cut is a front cut, so the time axis stays entry-aligned.
    let sch = schema();
    let mut st = Store::new(1024);
    for t in 0..100i64 {
        st.append(&sch, &Event::at(0, vec![Value::Int(1), Value::Int(t)], t))
            .expect("timed");
    }
    let dropped = st.truncate_older_than(99, 10);
    assert_eq!(dropped, 89, "G59 RED: retention dropped {dropped}, expected the 89 events older than 89");
    assert_eq!(st.len(), 11, "G59 RED: 11 in-window events expected, len={}", st.len());
    assert_eq!(st.time_at(0), Some(89), "G59 RED: the time axis is no longer aligned with entry 0");
    assert_eq!(st.time_at(10), Some(99));
    assert_eq!(st.time_dropped(), 89, "G59 RED: the time-drop counter did not publish the cut");
    // The floor still answers correctly afterwards, and the same call is now a no-op.
    let f = st.floor_position(99, 10).expect("in window");
    assert_eq!(st.time_at((f - st.first_pos() as i64) as usize), Some(89));
    assert_eq!(st.truncate_older_than(99, 10), 0, "G59 RED: an already-current cut dropped again");
    // A candidate far in the future empties the store: the honest answer is an empty window.
    assert_eq!(st.truncate_older_than(500, 10), 11);
    assert_eq!(st.len(), 0);
    assert_eq!(st.floor_position(500, 10), None);
    assert_eq!(st.time_dropped(), 100);
    // An untimed store has no "older than": it answers 0 and stays exactly as it was.
    let mut legacy = Store::new(64);
    for i in 0..5i64 {
        legacy
            .append(&sch, &Event::new(0, vec![Value::Int(1), Value::Int(i)]))
            .expect("legacy");
    }
    assert_eq!(legacy.truncate_older_than(1_000_000, 10), 0, "G59 RED: an untimed store was cut by time");
    assert_eq!(legacy.len(), 5);
    println!(
        "G59 retention: now=99 T=10 dropped 89 len 11 first-stamp 89; now=500 emptied; time_dropped=100; untimed untouched"
    );
}

#[test]
fn an_untimed_store_is_untimed_and_not_empty() {
    // **Safety.** `floor_position -> None` cannot tell "no time basis" from "empty window",
    // a deny rule that reads the first as the second (>=5 failures within 5m, so zero failures on
    // record, therefore allow) produces a false ALLOW. The verdict-facing answer names all three cases.
    let sch = schema();
    let mut legacy = Store::new(64);
    for i in 0..5i64 {
        legacy
            .append(&sch, &Event::new(0, vec![Value::Int(1), Value::Int(i)]))
            .expect("legacy");
    }
    assert_eq!(
        legacy.time_window(1_000_000, 10),
        jtl0::store::TimeWindow::Untimed,
        "G59 RED: an untimed store reported an empty window - the false-allow shape"
    );
    let mut timed = Store::new(64);
    for t in 0..10i64 {
        timed
            .append(&sch, &Event::at(0, vec![Value::Int(1), Value::Int(t)], t))
            .expect("timed");
    }
    // [9-5, 9] = [4, 9], inclusive, so the floor is the event stamped 4.
    assert_eq!(timed.time_window(9, 5), jtl0::store::TimeWindow::At(4));
    assert_eq!(
        timed.time_window(1000, 5),
        jtl0::store::TimeWindow::Empty,
        "G59 RED: a timed store with nothing in range did not answer Empty"
    );
    println!("G59 S1: untimed -> Untimed, timed-out-of-range -> Empty, in-range -> At(4) for [4,9]");
}

#[test]
fn a_capacity_refusal_poisons_every_window_that_covers_it() {
    // **Safety /.6.** The horizon refuses the write (right), but the refused event is then
    // missing from history, so a later decide under-counts - a false allow for a threshold rule. The
    // store keeps a high-water stamp of what it refused for capacity, and any window covering it is
    // known-incomplete until the stamp ages out. O(1).
    let sch = schema();
    let mut st = Store::new(10); // horizon of 10 positions
    for t in 0..10i64 {
        st.append(&sch, &Event::at(0, vec![Value::Int(1), Value::Int(t)], t))
            .expect("fits");
    }
    let refused = st.append(&sch, &Event::at(0, vec![Value::Int(1), Value::Int(10)], 10));
    assert!(
        matches!(refused, Err(StoreError::HorizonExceeded { len: 10, horizon: 10 })),
        "G59 RED: expected HorizonExceeded, got {refused:?}"
    );
    assert_eq!(st.len(), 10, "G59 RED: a refused append was written");
    assert_eq!(st.capacity_refusals(), 1, "G59 RED: the capacity refusal was not counted");
    assert_eq!(st.capacity_refused_time(), Some(10));
    // Windows covering the refused moment are known-incomplete; the window that has aged past it is not.
    assert!(st.window_covers_refused(12, 5), "G59 RED: [7,12] missed the refused stamp 10");
    assert!(st.window_covers_refused(10, 0), "G59 RED: the exact moment was not covered");
    assert!(!st.window_covers_refused(20, 5), "G59 RED: [15,20] was poisoned by a stamp outside it");
    assert!(!st.window_covers_refused(4, 3), "G59 RED: [1,4] was poisoned by a later stamp");
    // And it is monotone: a later refusal moves the mark, never rewinds it.
    assert!(st.append(&sch, &Event::at(0, vec![Value::Int(1), Value::Int(11)], 11)).is_err());
    assert_eq!(st.capacity_refused_time(), Some(11));
    assert_eq!(st.capacity_refusals(), 2);
    println!("G59 S2: refusals=2 high-water=11; [7,12] covered, [15,20] not, [1,4] not; len stayed 10");
}
