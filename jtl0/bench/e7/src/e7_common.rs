// Copyright (c) Microsoft Corporation.
// Licensed under the MIT License.

//! E7 shared fixture code: the trace, the candidate grid, and the labels.
//!
//! **One generator writes the files once; both engines read the same bytes.** Neither side
//! may regenerate the stream inside its own process — that is the whole point of the shape
//! comparison, and the failure mode this harness has been burned by (two log families from
//! two builds averaged into one row).
//!
//! The format is flat single-line JSON objects, parsed by hand: the harness has no serde
//! dependency and adding one would move the dependency pins of both engine sides.

use std::fs;

#[derive(Clone, Debug)]
pub struct Ev {
    pub who: i64,
    pub where_: i64,
    pub n: i64,
}

#[derive(Clone, Debug)]
pub enum Op {
    Ev(Ev),
    Cut {
        k: usize,
        round: usize,
    },
    Ask {
        cand: String,
        round: usize,
        sample: usize,
    },
}

#[derive(Clone, Debug)]
pub struct Cand {
    pub id: String,
    pub who: i64,
    pub where_: i64,
    pub n: i64,
    pub shape: String,
}

/// Read the string value of `"key":"value"` in a flat JSON object line.
pub fn json_str(line: &str, key: &str) -> Option<String> {
    let pat = format!("\"{key}\":\"");
    let i = line.find(&pat)? + pat.len();
    let rest = &line[i..];
    let end = rest.find('"')?;
    Some(rest[..end].to_string())
}

/// Read the integer value of `"key":123` in a flat JSON object line.
pub fn json_int(line: &str, key: &str) -> Option<i64> {
    let pat = format!("\"{key}\":");
    let i = line.find(&pat)? + pat.len();
    let rest = &line[i..];
    let end = rest
        .find(|c: char| !(c == '-' || c.is_ascii_digit()))
        .unwrap_or(rest.len());
    rest[..end].parse().ok()
}

pub fn load_trace(path: &str) -> Vec<Op> {
    let text = fs::read_to_string(path).expect("trace.jsonl must exist (run ./run.sh e7-gen)");
    let mut ops = Vec::new();
    for line in text.lines() {
        let line = line.trim();
        if line.is_empty() {
            continue;
        }
        match json_str(line, "op").unwrap_or_default().as_str() {
            "ev" => ops.push(Op::Ev(Ev {
                who: json_int(line, "who").expect("who"),
                where_: json_int(line, "where").expect("where"),
                n: json_int(line, "n").expect("n"),
            })),
            "cut" => ops.push(Op::Cut {
                k: json_int(line, "k").expect("k") as usize,
                round: json_int(line, "round").expect("round") as usize,
            }),
            "ask" => ops.push(Op::Ask {
                cand: json_str(line, "cand").expect("cand"),
                round: json_int(line, "round").expect("round") as usize,
                sample: json_int(line, "sample").unwrap_or(0) as usize,
            }),
            other => panic!("unknown trace op `{other}` in {path}"),
        }
    }
    ops
}

pub fn load_grid(path: &str) -> Vec<Cand> {
    let text = fs::read_to_string(path).expect("candidates.json must exist (run ./run.sh e7-gen)");
    let mut out = Vec::new();
    for line in text.lines() {
        let line = line.trim();
        if !line.contains("\"id\":\"") {
            continue;
        }
        out.push(Cand {
            id: json_str(line, "id").expect("id"),
            who: json_int(line, "who").expect("who"),
            where_: json_int(line, "where").expect("where"),
            n: json_int(line, "n").expect("n"),
            shape: json_str(line, "shape").expect("shape"),
        });
    }
    out
}

/// A short, single-line, machine-readable form of a jtl0 verdict, for the join.
pub fn jtl0_label(v: &str) -> String {
    v.replace(['\n', '\r'], " ")
}

/// Accumulator for engine counters: keep the delta per shape over the whole run.
#[derive(Default, Clone, Copy)]
pub struct CounterAcc {
    pub decisions: u64,
    pub decision_steps: u64,
    pub rebuild_events: u64,
    pub partition_rebuilds: u64,
    pub dir_probes: u64,
    pub dir_reposts: u64,
    pub fallback_scans: u64,
    pub fallback_probes: u64,
    pub fallback_answers: u64,
    pub keys_over_cap: u64,
    pub uncert_key_cap: u64,
    // The four attribution counters jtl0 publishes for a keyed decide: the split of its charged
    // step count, plus the walk it does **not** charge (`replay_positions_examined`).
    pub replay_positions_examined: u64,
    pub replay_own_events: u64,
    pub fold_charges: u64,
    pub directory_postings_used: u64,
}

impl CounterAcc {
    pub fn add(&mut self, d: &CounterAcc) {
        self.decisions += d.decisions;
        self.decision_steps += d.decision_steps;
        self.rebuild_events += d.rebuild_events;
        self.partition_rebuilds += d.partition_rebuilds;
        self.dir_probes += d.dir_probes;
        self.dir_reposts += d.dir_reposts;
        self.fallback_scans += d.fallback_scans;
        self.fallback_probes += d.fallback_probes;
        self.fallback_answers += d.fallback_answers;
        self.keys_over_cap += d.keys_over_cap;
        self.uncert_key_cap += d.uncert_key_cap;
        self.replay_positions_examined += d.replay_positions_examined;
        self.replay_own_events += d.replay_own_events;
        self.fold_charges += d.fold_charges;
        self.directory_postings_used += d.directory_postings_used;
    }
}

/// One shape row: latency samples plus the engine's own counter deltas.
pub struct Shape {
    pub name: String,
    pub costs: Vec<u128>,
    pub counters: CounterAcc,
}

impl Shape {
    pub fn new(name: &str) -> Self {
        Self {
            name: name.to_string(),
            costs: Vec::new(),
            counters: CounterAcc::default(),
        }
    }
}
