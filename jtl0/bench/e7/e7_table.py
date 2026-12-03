#!/usr/bin/env python3
# Copyright (c) Microsoft Corporation.
# Licensed under the MIT License.
"""E7 table renderer: collapse the per-repetition SAMPLE lines into one row per shape.

Usage: e7_table.py <log> [...]

Large within-process ranges are flagged; neither that flag nor a low median certifies
tail latency on a shared machine. Per-repetition medians are printed separately.
"""
import re
import sys
from collections import defaultdict

S = re.compile(r"SAMPLE tag=(\S+) n=(\d+) median_ns=(\d+) min_ns=(\d+) max_ns=(\d+)")
KV = re.compile(r"KV tag=(e7(?:j|u)?_[^ ]+) (.*)")


def main(paths):
    for path in paths:
        rows = defaultdict(list)
        kvs = defaultdict(list)
        rep = 0
        for line in open(path, errors="replace"):
            m = re.search(r"===== REP (\d+)/", line)
            if m:
                rep = int(m.group(1))
            m = S.search(line)
            if m:
                rows[m.group(1)].append(
                    (rep, int(m.group(2)), int(m.group(3)), int(m.group(4)), int(m.group(5)))
                )
                continue
            m = KV.search(line)
            if m:
                kvs[m.group(1)].append((rep, m.group(2)))
        print(f"### {path}")
        print("| tag | n/rep | median ns | rep median range ns | min ns | max ns | reps | spread |")
        print("|---|---|---|---|---|---|---|---|")
        for tag in sorted(rows):
            vs = rows[tag]
            meds = sorted(v[2] for v in vs)
            med = meds[len(meds) // 2]
            lo = min(v[3] for v in vs)
            hi = max(v[4] for v in vs)
            n = vs[0][1]
            spread = hi / max(1, med)
            flag = "SPREAD>3x" if spread > 3 else "ok"
            print(f"| {tag} | {n} | {med} | {min(meds)}-{max(meds)} | {lo} | {hi} | {len(vs)} | {spread:.1f}x {flag} |")
        print()
        print("KV rows (rep 1):")
        for tag in sorted(kvs):
            first = kvs[tag][0]
            same = all(v[1] == first[1] for _, v in kvs[tag])
            print(f"  {tag}: {first[1]}")
            if not same:
                print(f"    (reps: {[v[1] for _, v in kvs[tag]]})")


if __name__ == "__main__":
    main(sys.argv[1:])
