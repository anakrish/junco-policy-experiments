// Copyright (c) Microsoft Corporation.
// Licensed under the MIT License.

// e7_gen [out_dir] [scenario]
// The shared writer preserves the original trace bytes and candidate order.
#[path = "../fixture.rs"]
mod fixture;

fn main() {
    let out_dir = std::env::args()
        .nth(1)
        .unwrap_or_else(|| "results/e7-trace".to_string());
    let scenario = std::env::args()
        .nth(2)
        .unwrap_or_else(|| "windowed".to_string());
    fixture::write(&out_dir, &scenario);
}
