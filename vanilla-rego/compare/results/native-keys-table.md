# Native-key matched benchmarks

2026-12-04; 30 samples, 500 ms warmup, 2 s target measurement per case.
Engines and suites ran sequentially, Junco first, on the shared machine.
RVM: tracking mimalloc; 64 KiB / 10,000 instructions / 5 ms, timer interval 16.
Junco: system allocator, existing engine defaults.

Full replay includes input construction, all feeds/queries, state updates and verdict checks.
Snapshot query excludes seeding and candidate preparation; it uses warmed, unchanged state.
All figures are means/estimates per logical operation, not tail latencies.

| Benchmark | Junco us/op | RVM Rego us/op | Faster |
| --- | ---: | ---: | --- |
| full_replay/audit/frozen/keys-1/8000 | 0.123 | 3.696 | 30.12x faster Junco |
| full_replay/audit/frozen/keys-20/8000 | 0.142 | 3.718 | 26.24x faster Junco |
| full_replay/audit/growing/keys-1/500 | 0.175 | 3.356 | 19.14x faster Junco |
| full_replay/audit/growing/keys-1/8000 | 0.177 | 3.405 | 19.24x faster Junco |
| full_replay/audit/growing/keys-20/500 | 3.076 | 3.407 | 1.11x faster Junco |
| full_replay/audit/growing/keys-20/8000 | 45.809 | 3.369 | 13.60x faster Rego |
| full_replay/audit/witness/keys-1/gap-0/8000 | 0.193 | 3.351 | 17.33x faster Junco |
| full_replay/audit/witness/keys-1/gap-7999/8000 | 0.181 | 3.330 | 18.44x faster Junco |
| full_replay/audit/witness/keys-17/gap-0/8000 | 7.306 | 3.328 | 2.20x faster Rego |
| full_replay/audit/witness/keys-17/gap-7983/8000 | 0.209 | 3.474 | 16.63x faster Junco |
| full_replay/e7/append-all | 27.177 | 5.453 | 4.98x faster Rego |
| full_replay/e7/append1 | 0.055 | 6.322 | 115.50x faster Junco |
| full_replay/e7/append7 | 0.129 | 6.070 | 47.10x faster Junco |
| full_replay/e7/snapshot | 0.058 | 6.025 | 103.19x faster Junco |
| full_replay/progress/prior_edit/16 | 0.136 | 2.973 | 21.81x faster Junco |
| full_replay/progress/prior_edit/16384 | 0.129 | 2.812 | 21.80x faster Junco |
| full_replay/progress/prior_edit/4096 | 0.130 | 2.832 | 21.85x faster Junco |
| full_replay/progress/prior_edit/8192 | 0.130 | 2.904 | 22.40x faster Junco |
| full_replay/progress/release_approval/16 | 0.144 | 3.494 | 24.26x faster Junco |
| full_replay/progress/release_approval/16384 | 0.137 | 3.171 | 23.22x faster Junco |
| full_replay/progress/release_approval/4096 | 0.137 | 3.125 | 22.74x faster Junco |
| full_replay/progress/release_approval/8192 | 0.136 | 3.166 | 23.27x faster Junco |
| snapshot_query/audit/frozen/keys-1/8000 | 0.098 | 3.331 | 34.01x faster Junco |
| snapshot_query/audit/frozen/keys-20/8000 | 0.291 | 3.382 | 11.60x faster Junco |
| snapshot_query/audit/witness/keys-1/gap-0/8000 | 0.101 | 3.264 | 32.29x faster Junco |
| snapshot_query/audit/witness/keys-1/gap-7999/8000 | 0.102 | 3.255 | 31.93x faster Junco |
| snapshot_query/audit/witness/keys-17/gap-0/8000 | 89.247 | 3.356 | 26.60x faster Rego |
| snapshot_query/audit/witness/keys-17/gap-7983/8000 | 0.268 | 3.346 | 12.50x faster Junco |
| snapshot_query/e7/snapshot | 0.082 | 3.954 | 48.31x faster Junco |
| snapshot_query/progress/prior_edit/16 | 0.098 | 3.426 | 34.96x faster Junco |
| snapshot_query/progress/prior_edit/16384 | 0.097 | 3.438 | 35.28x faster Junco |
| snapshot_query/progress/prior_edit/4096 | 0.097 | 3.425 | 35.16x faster Junco |
| snapshot_query/progress/prior_edit/8192 | 0.098 | 3.440 | 35.16x faster Junco |
| snapshot_query/progress/release_approval/16 | 0.098 | 4.625 | 47.17x faster Junco |
| snapshot_query/progress/release_approval/16384 | 0.099 | 4.630 | 46.74x faster Junco |
| snapshot_query/progress/release_approval/4096 | 0.099 | 4.605 | 46.69x faster Junco |
| snapshot_query/progress/release_approval/8192 | 0.098 | 4.650 | 47.28x faster Junco |

Paired estimates, confidence intervals, configuration and revisions: `native-keys-budgeted.json`.
All 15 compile and 19 standalone replay cases also completed: `native-keys-standalone.json`.
No limit failures occurred. Verdicts and exact expected benchmark inventories were verified.
