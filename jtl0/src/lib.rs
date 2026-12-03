// Copyright (c) Microsoft Corporation.
// Licensed under the MIT License.

//! jtl0 — the kernel slice of a bounded, time-windowed policy engine: the certified
//! pattern algebra, load-time admission, bounded per-key state, and the gate suite that pins
//! those guarantees. The reference oracle, the corpus generator and its PRNG are **not** part
//! of the default surface: they are built under `cfg(test)` or `--features reference` (see the
//! module gates below).
//!
//! # no_std
//!
//! The kernel is `no_std`-capable: it needs [`alloc`] (a `String` in every refusal
//! payload and every deny reason) and nothing else from `std`. `std` is a **default
//! feature** so `cargo test` keeps working unchanged,
//! `cargo build --no-default-features` proves the `no_std` build (gate G8).
//! `tools/check-no-std.sh` keeps `src/` free of `std::` paths outside `cfg(test)`
//! (gate G9). Nothing here reads a clock (`pattern::WINDOW_SEAM`), spawns a thread, or uses
//! `Instant` / `Rc` / `Mutex` / `std::error::Error`; shared ownership is `alloc::sync::Arc`,
//! and the engine types' `Send` / `Sync` bounds are asserted below.
#![cfg_attr(not(any(test, feature = "std")), no_std)]

extern crate alloc;

pub mod admit;
pub mod eval;
pub mod guard;
pub mod parse;
pub mod render;
pub mod partition;
pub mod pattern;
pub mod report;
pub mod state;
pub mod store;
pub mod value;

// Thread portability, checked by the compiler. The owned engine types are `Send`, so a shard
// (one store + one monitor per key range) can be moved to and owned by its own thread; the
// read-only inputs (`Store` between commits, `LoadedPolicy`, a `Verdict`) are `Sync`, so they
// can be shared by reference. Shared ownership uses `alloc::sync::Arc`, which needs no `std`.
// A change that reintroduces `Rc` (or another non-`Send` type) fails to compile here.
const _: () = {
    const fn send<T: Send>() {}
    const fn sync<T: Sync>() {}
    send::<eval::Monitor>();
    send::<eval::Verdict>();
    send::<store::Store>();
    send::<admit::LoadedPolicy>();
    send::<report::Report>();
    send::<value::TextIntern>();
    sync::<eval::Verdict>();
    sync::<store::Store>();
    sync::<admit::LoadedPolicy>();
};

// The three modules below are test and reference tooling, not kernel surface, and they are
// deliberately absent from the default public API. Two of them are also cost hazards if a host
// that loads untrusted policy text happens to call them: `oracle::lang` enumerates every `Seq`
// split and every `Star` factorization of the whole retained store with no meter, no budget and
// no depth cap (a nested-`Star` policy the engine answers in microseconds takes the oracle
// seconds), and `gen` builds policies and stores from a seed. `cfg(test)` covers this crate's own
// unit-test build; the gate suite and the examples get them through the `reference` feature,
// requested by the package's self dev-dependency, which no downstream consumer inherits.
// `tools/check-default-surface.sh` is the gate that keeps them out of the default surface.
#[cfg(any(test, feature = "reference"))]
pub mod gen;
#[cfg(any(test, feature = "reference"))]
pub mod oracle;
#[cfg(any(test, feature = "reference"))]
pub mod rng;
