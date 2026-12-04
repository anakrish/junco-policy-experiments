#!/usr/bin/env python3
"""Generate once, benchmark isolated engines, and join only fresh matched results."""

import argparse
from datetime import datetime, timezone
import hashlib
import json
import math
import os
from pathlib import Path
import subprocess
import sys
import time

ROOT = Path(__file__).resolve().parent
REPO = ROOT.parents[1]
SCENARIOS = ("append-all", "append7", "append1", "snapshot")


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def verify_e7(raw_root, archive_root):
    for scenario in SCENARIOS:
        manifest = archive_root / scenario / "fixture.sha256"
        for line in manifest.read_text().splitlines():
            expected, original = line.split(maxsplit=1)
            name = Path(original).name
            if name not in ("trace.jsonl", "candidates.json"):
                raise ValueError(f"unexpected archived fixture name: {name}")
            path = raw_root / scenario / name
            if digest(path) != expected:
                raise ValueError(f"E7 fixture differs from recorded bytes: {path}")


def benchmark_ids(inventory):
    names = {
        line.removesuffix(": benchmark").strip()
        for line in inventory.splitlines()
        if line.endswith(": benchmark")
    }
    if not names:
        raise ValueError("no matching benchmarks in Criterion inventory")
    return names


def read_estimates(target, started_ns, expected_ids):
    results = {}
    for path in (target / "criterion").glob("**/new/estimates.json"):
        if path.stat().st_mtime_ns < started_ns:
            continue
        info = json.loads(path.with_name("benchmark.json").read_text())
        estimates = json.loads(path.read_text())
        estimate = estimates["slope"] or estimates["mean"]
        name = info["full_id"]
        if name in results:
            raise ValueError(f"duplicate benchmark result: {name}")
        results[name] = {
            "operations": info["throughput"]["Elements"],
            "ns_per_iteration": estimate["point_estimate"],
            "confidence_interval_ns": estimate["confidence_interval"],
        }
    if not results:
        raise ValueError(f"no fresh benchmark measurements under {target}")
    if results.keys() != expected_ids:
        raise ValueError(
            "incomplete benchmark measurements: "
            f"missing={sorted(expected_ids - results.keys())}, "
            f"unexpected={sorted(results.keys() - expected_ids)}"
        )
    return results


def read_configuration(path, started_ns):
    if path.stat().st_mtime_ns < started_ns:
        raise ValueError(f"stale engine configuration: {path}")
    configuration = json.loads(path.read_text())
    if not isinstance(configuration, dict) or not configuration:
        raise ValueError(f"invalid engine configuration: {path}")
    return configuration


def join_results(junco, rego):
    if junco.keys() != rego.keys():
        raise ValueError(
            "unmatched benchmark IDs: "
            f"Junco-only={sorted(junco.keys() - rego.keys())}, "
            f"Rego-only={sorted(rego.keys() - junco.keys())}"
        )
    rows = []
    for name in sorted(junco):
        j, r = junco[name], rego[name]
        if j["operations"] != r["operations"] or j["operations"] <= 0:
            raise ValueError(f"operation counts differ for {name}")
        operations = j["operations"]
        if any(
            not math.isfinite(result["ns_per_iteration"])
            or result["ns_per_iteration"] <= 0
            for result in (j, r)
        ):
            raise ValueError(f"nonpositive or nonfinite measurement for {name}")
        ratio = r["ns_per_iteration"] / j["ns_per_iteration"]
        rows.append({
            "benchmark": name,
            "operations": operations,
            "junco_ns_per_operation": j["ns_per_iteration"] / operations,
            "rego_ns_per_operation": r["ns_per_iteration"] / operations,
            "rego_over_junco_time": ratio,
            "faster_engine": "Junco" if ratio > 1 else "Rego" if ratio < 1 else "Tie",
            "speedup": max(ratio, 1 / ratio),
            "junco": j,
            "rego": r,
        })
    return rows


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--test", action="store_true", help="conformance/smoke only")
    parser.add_argument("--order", choices=("junco-first", "rego-first"), default="junco-first")
    parser.add_argument("criterion", nargs=argparse.REMAINDER, help="Criterion arguments after --")
    args = parser.parse_args()
    criterion = args.criterion
    if criterion[:1] == ["--"]:
        criterion = criterion[1:]
    smoke = args.test or "--test" in criterion
    if args.test and "--test" not in criterion:
        criterion.append("--test")

    env = os.environ.copy()
    env.setdefault("CARGO_BUILD_JOBS", "2")
    env.setdefault("RAYON_NUM_THREADS", "2")
    suite = ROOT / "target/shared-traces.json"
    subprocess.run(
        ["cargo", "+1.98.1", "run", "--locked", "--release",
         "--manifest-path", str(ROOT / "Cargo.toml"), "--", str(suite)],
        check=True, env=env,
    )
    verify_e7(
        suite.parent / "e7-raw",
        REPO / "jtl0/bench/e7/results/corrected-20261203",
    )
    checksum = digest(suite)
    env["VANILLA_COMPARE_SUITE"] = str(suite)
    print(f"Shared trace SHA-256: {checksum}", flush=True)

    engines = ["junco", "rego"] if args.order == "junco-first" else ["rego", "junco"]
    measured = {}
    configurations = {}
    for engine in engines:
        if digest(suite) != checksum:
            raise ValueError("shared suite changed between engine runs")
        target = ROOT / engine / "target"
        metadata = target / "run-config.json"
        env["VANILLA_COMPARE_METADATA"] = str(metadata)
        command = [
            "cargo", "+1.98.1", "bench", "--locked",
            "--manifest-path", str(ROOT / engine / "Cargo.toml"),
            "--target-dir", str(target), "--bench", "matched", "--", *criterion,
        ]
        if not smoke:
            inventory = subprocess.run(
                [*command, "--list"], check=True, env=env,
                stdout=subprocess.PIPE, text=True,
            )
            expected_ids = benchmark_ids(inventory.stdout)
        started = time.time_ns()
        subprocess.run(
            command, check=True, env=env,
        )
        if digest(suite) != checksum:
            raise ValueError("shared suite changed during benchmark")
        configurations[engine] = read_configuration(metadata, started)
        if not smoke:
            measured[engine] = read_estimates(target, started, expected_ids)

    if smoke:
        print("Both engines passed shared-trace and semantic-edge-case conformance.")
        return
    rows = join_results(measured["junco"], measured["rego"])
    report = {
        "suite_sha256": checksum,
        "order": engines,
        "measured_at": datetime.now(timezone.utc).isoformat(),
        "criterion_arguments": criterion,
        "configuration": configurations,
        "junco_rev": json.loads(suite.read_text())["junco_rev"],
        "regorus_rev": json.loads(suite.read_text())["regorus_rev"],
        "rows": rows,
    }
    output = ROOT / "target/comparison.json"
    output.write_text(json.dumps(report, indent=2) + "\n")
    print("\n| Benchmark | Junco us/op | Rego us/op | Faster |")
    print("|---|---:|---:|---:|")
    for row in rows:
        faster = (
            "Equal" if row["faster_engine"] == "Tie"
            else f"{row['speedup']:.2f}x faster {row['faster_engine']}"
        )
        print(
            f"| {row['benchmark']} | {row['junco_ns_per_operation'] / 1000:.3f} "
            f"| {row['rego_ns_per_operation'] / 1000:.3f} "
            f"| {faster} |"
        )
    print(f"\nSaved {output}")


if __name__ == "__main__":
    try:
        main()
    except (OSError, ValueError, subprocess.CalledProcessError) as error:
        print(f"comparison failed: {error}", file=sys.stderr)
        sys.exit(1)
