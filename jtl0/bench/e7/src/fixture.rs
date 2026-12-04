// Copyright (c) Microsoft Corporation.
// Licensed under the MIT License.

//! The E7 fixture writer, shared by the original E7 runner and the Rego comparison.

use std::fs;
use std::io::Write;

const CUT_EVERY: usize = 10;
const CUT: usize = 16;
const HOT: [i64; 5] = [100, 101, 102, 103, 104];
const FILLER: i64 = 9_000;
const FILLER_N: i64 = 24;
const OVER: i64 = 7_000;
const OVER_N: i64 = 8;
const NEVER: i64 = 5_000;
const NEVER_N: i64 = 24;

pub fn write(out_dir: &str, scenario: &str) {
    let (rounds, retention, repeats) = match scenario {
        "windowed" => (300, true, 1),
        "append-all" | "append7" | "append1" => (280, false, 1),
        "snapshot" => (280, false, 8),
        other => panic!(
            "unknown scenario `{other}` (windowed | append-all | append7 | append1 | snapshot)"
        ),
    };
    fs::create_dir_all(out_dir).expect("create trace dir");
    let trace_path = format!("{out_dir}/trace.jsonl");
    let grid_path = format!("{out_dir}/candidates.json");
    let mut trace = fs::File::create(&trace_path).expect("create trace.jsonl");
    let mut events = 0usize;
    let mut cuts = 0usize;
    let mut asks = 0usize;

    let mut grid: Vec<(String, i64, i64, &str)> = Vec::new();
    for k in HOT {
        grid.push((format!("c-hot-{k}"), k, 0, "hot"));
    }
    for i in 0..NEVER_N {
        grid.push((format!("c-never-{}", NEVER + i), NEVER + i, 0, "never_seen"));
    }
    for i in 0..OVER_N {
        grid.push((format!("c-over-{}", OVER + i), OVER + i, 0, "fed_extra"));
    }
    grid.push(("c-resource-102".to_string(), 102, 1, "other_resource"));
    match scenario {
        "append7" => grid.retain(|(_, who, _, _)| HOT.contains(who) || *who == NEVER),
        "append1" | "snapshot" => grid.retain(|(_, who, _, _)| *who == NEVER),
        _ => {}
    }

    for round in 0..rounds {
        if retention && round > 0 && round % CUT_EVERY == 0 {
            writeln!(trace, "{{\"op\":\"cut\",\"k\":{CUT},\"round\":{round}}}").expect("write cut");
            cuts += 1;
        }
        writeln!(trace, "{{\"op\":\"ev\",\"who\":102,\"where\":1,\"n\":1}}")
            .expect("write cross-resource event");
        events += 1;
        for k in HOT {
            let n: i64 = match k {
                100 | 101 => 1,
                102 => {
                    if round == 3 {
                        1
                    } else {
                        0
                    }
                }
                103 => {
                    if round % 4 == 0 {
                        1
                    } else {
                        0
                    }
                }
                104 => {
                    if round == 2 {
                        1
                    } else {
                        -1
                    }
                }
                _ => 0,
            };
            if n < 0 {
                continue;
            }
            writeln!(trace, "{{\"op\":\"ev\",\"who\":{k},\"where\":0,\"n\":{n}}}")
                .expect("write ev");
            events += 1;
        }
        for i in 0..OVER_N {
            if (3..=10).contains(&round) {
                writeln!(
                    trace,
                    "{{\"op\":\"ev\",\"who\":{},\"where\":0,\"n\":1}}",
                    OVER + i
                )
                .expect("write ev");
                events += 1;
            }
        }
        for i in 0..FILLER_N {
            writeln!(
                trace,
                "{{\"op\":\"ev\",\"who\":{},\"where\":0,\"n\":0}}",
                FILLER + i
            )
            .expect("write ev");
            events += 1;
        }
        for (id, _, _, _) in &grid {
            for sample in 0..repeats {
                writeln!(
                    trace,
                    "{{\"op\":\"ask\",\"cand\":\"{id}\",\"round\":{round},\"sample\":{sample}}}"
                )
                .expect("write ask");
                asks += 1;
            }
        }
    }
    trace.flush().expect("flush trace");

    let mut grid_file = fs::File::create(&grid_path).expect("create candidates.json");
    writeln!(grid_file, "{{\"grid\":[").expect("write grid");
    for (i, (id, who, where_, shape)) in grid.iter().enumerate() {
        writeln!(
            grid_file,
            "  {{\"id\":\"{id}\",\"who\":{who},\"where\":{where_},\"n\":0,\"shape\":\"{shape}\"}}{}",
            if i + 1 == grid.len() { "" } else { "," }
        )
        .expect("write cand");
    }
    writeln!(grid_file, "]}}").expect("write grid");
    grid_file.flush().expect("flush grid");
    println!(
        "KV tag=e7_fixture scenario={scenario} trace={trace_path} grid={grid_path} rounds={rounds} events={events} cuts={cuts} cut_size={CUT} cut_every={CUT_EVERY} candidates={} asks={asks} distinct_fed_keys={}",
        grid.len(),
        HOT.len() as i64 + FILLER_N + OVER_N + 1
    );
}
