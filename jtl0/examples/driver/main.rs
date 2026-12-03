// Copyright (c) Microsoft Corporation.
// Licensed under the MIT License.

//! The regression driver — the hand-run scenario that surfaced defects 2, 3 and 4
//! ( /, gate G18 / G19 / G20).
//!
//! A three-rule textual policy, one rule **deliberately refused** at load (a mid-stream
//! `~`), six appended events, then decisions against all three rule ids. Everything
//! hand-run driver got wrong is printed here: the *why*-class of the refused rule id,
//! witness positions of each denial, and the counters of the run.
//!
//! The scenario lives in `scenario.rs` and is compiled by `tests/g20_counters.rs` too, so
//! this printed output is asserted by the suite rather than eyeballed.

#[path = "scenario.rs"]
mod scenario;

fn main() {
    print!("{}", scenario::report());
}
