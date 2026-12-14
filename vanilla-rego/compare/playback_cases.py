#!/usr/bin/env python3
"""Run only selected ENGINE:USERS playback cases, one repetition per case."""

import argparse
from datetime import datetime, timezone
from decimal import Decimal
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys

import playback
import plot_playback


def case_argument(value):
    try:
        engine, count = value.split(":")
        users = int(count)
        if engine not in playback.ENGINES or not 0 < users < 2**32:
            raise ValueError
        return engine, users
    except ValueError:
        raise argparse.ArgumentTypeError("expected ENGINE:USERS with engine junco, rego, tldr or dogwood") from None


def append_result(report, saved, case, config):
    for name in playback.SOURCES:
        if saved["source_sha256"].get(name) != report["source_sha256"][name]:
            raise ValueError(f"source mismatch: {name}")
    for name, digest in saved["source_sha256"].items():
        if report["source_sha256"].get(name) != digest:
            raise ValueError(f"source mismatch: {name}")
    matches = [
        row for row in saved["rows"]
        if row["engine"] == case["engine"] and row["config"] == config
    ]
    if not matches:
        raise ValueError(f"no matching measurement for {case['id']}")
    row = matches[0].copy()
    playback.validate_report(row, config)
    if "cpu" in report.get("methodology", {}):
        cpu = report["methodology"]["cpu"]
        if saved["host"]["requested_cpu"] != cpu:
            raise ValueError("reused measurement does not match the requested CPU")
        affinity = row.get("cpu_affinity")
        if cpu is not None and affinity is not None and affinity != str(cpu):
            raise ValueError("recorded CPU affinity disagrees with the host/CPU metadata")
    if report.get("host") is not None and report["host"] != saved["host"]:
        raise ValueError("cannot combine measurements with different host/CPU metadata")
    proof = saved["conformance"][row["conformance_id"]]
    verified = proof["reports"][case["engine"]]
    playback.validate_conformance(
        verified, config,
        playback.arrivals_before(config, config["warmup_ms"] + config["measurement_ms"]),
    )
    for field in ("workload", "input_mode", "junco_rev", "regorus_rev"):
        if row[field] != verified[field]:
            raise ValueError(f"measurement and full-replay proof disagree: {field}")
    report["host"] = saved["host"]
    row["conformance_id"] = case["id"]
    row["case_id"] = case["id"]
    report["conformance"][case["id"]] = proof
    report["rows"].append(row)
    case["result"] = (
        "ERROR" if row["error"] is not None
        else "PASS" if row["completed_in_window"] / row["offered"] >= config["min_completion_ratio"]
        else "FAIL"
    )
    case["status"] = "engine_error" if row["error"] is not None else "completed"
    case["original_strict_sustained"] = row["sustained"]
    case["completion_ratio"] = row["completed_in_window"] / row["offered"]
    case["achieved_per_second"] = row["achieved_per_second"]
    case["offered_per_second"] = row["offered_per_second"]
    if row.get("peak_rss_kib") is not None and row.get("rss_before_kib") is not None:
        # Peak RSS includes the prepared-input pool; the difference approximates engine state.
        case["peak_rss_mib"] = row["peak_rss_kib"] / 1024
        case["engine_state_rss_mib"] = (row["peak_rss_kib"] - row["rss_before_kib"]) / 1024
    case["selected_repetition"] = row["repeat"]
    return row


def save(report, output):
    report["updated_at"] = datetime.now(timezone.utc).isoformat()
    report["summary"] = playback.summarize(report["rows"])
    temporary = output / "comparison.json.tmp"
    temporary.write_text(json.dumps(report, indent=2) + "\n")
    temporary.replace(output / "comparison.json")
    if report["rows"] or report["failures"]:
        plot_playback.plot_original(report, output / "throughput.svg")
        plot_playback.plot(report, output / "capacity-and-latency.svg")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--cases", nargs="+", type=case_argument, required=True)
    parser.add_argument("--output", type=Path, required=True, help="new output directory")
    parser.add_argument("--reuse", nargs="*", type=Path, default=[],
                        help="completed comparison.json files; select the first matching recorded repetition")
    # 0.96 calls/user/s: 25 s and 125 s hold exactly 6 and 30 four-event cycles
    # per user, so every group size offers the same event multiset.
    parser.add_argument("--warmup", type=lambda value: playback.scaled_decimal(value, 1000, True), default=25000)
    parser.add_argument("--seconds", type=lambda value: playback.scaled_decimal(value, 1000), default=125000)
    parser.add_argument("--per-user-rate", type=lambda value: playback.scaled_decimal(value, 1000), default=960)
    parser.add_argument("--group-size", type=playback.positive_int, default=17)
    parser.add_argument("--cpu", type=int)
    parser.add_argument("--verification-timeout", type=playback.positive_int,
                        help="optional full-replay timeout in seconds")
    parser.add_argument("--memory-max", help="systemd MemoryMax for each timed engine process")
    parser.add_argument("--verify-memory-max", help="systemd MemoryMax for each full-replay process")
    args = parser.parse_args()
    if len(set(args.cases)) != len(args.cases):
        parser.error("--cases must be distinct")
    if args.cpu is not None and args.cpu not in os.sched_getaffinity(0):
        parser.error("--cpu must be in this process's allowed CPU set")
    if args.per_user_rate >= 2**32:
        parser.error("--per-user-rate exceeds the driver's u32 millihertz range")
    if args.group_size >= 2**32:
        parser.error("--group-size exceeds the driver's u32 range")
    reuse = [(path, json.loads(path.read_text())) for path in args.reuse]
    engines = [engine for engine in playback.ENGINES if any(case[0] == engine for case in args.cases)]
    sources = playback.fingerprints(engines)
    args.output.mkdir(parents=True, exist_ok=False)
    config = {
        "per_user_millihz": args.per_user_rate, "warmup_ms": args.warmup,
        "measurement_ms": args.seconds, "drain_ms": 1000, "max_p99_ms": 100,
        "min_completion_ratio": 0.99, "capacity": False,
        "group_size": args.group_size,
    }
    report = {
        "workload": playback.WORKLOAD, "input_mode": playback.INPUT_MODE,
        "started_at": datetime.now(timezone.utc).isoformat(), "campaign_status": "running",
        "assessment": {
            "criterion": "in-window-completion", "min_completion_ratio": 0.99,
            "latency_and_backlog": "observations, not throughput-boundary criteria",
            "engine_errors": "operational errors, not measured throughput plateaus",
        },
        "methodology": {
            "warmup_seconds": args.warmup / 1000, "measurement_seconds": args.seconds / 1000,
            "repeats": 1, "drain_seconds": 1, "cpu": args.cpu,
            "per_user_calls_per_second": args.per_user_rate / 1000,
            "min_completion_ratio": 0.99, "max_p99_ms": 100,
            "group_size": args.group_size,
            "memory_max": args.memory_max, "verify_memory_max": args.verify_memory_max,
            "correctness": "complete independent literal-history replay before timing",
            "reuse_selection": "first matching recorded repetition, never best",
        },
        "source_sha256": sources, "local_repositories": playback.provenance(engines),
        "orchestration_sha256": {
            name: hashlib.sha256((playback.ROOT / name).read_bytes()).hexdigest()
            for name in ("playback_cases.py", "plot_playback.py")
        },
        "command": [sys.executable, *sys.argv],
        "cases": [
            {"id": f"{engine}-{users}", "engine": engine, "users": users, "status": "pending"}
            for engine, users in args.cases
        ],
        "rows": [], "conformance": {}, "failures": [],
    }
    save(report, args.output)
    for case in report["cases"]:
        if playback.fingerprints(engines) != sources:
            raise ValueError("benchmark sources changed; refusing a mixed-source batch")
        expected = dict(config, users=case["users"])
        if playback.offered_calls(expected) == 0:
            raise ValueError(f"no measurement arrivals for {case['id']}")
        case["status"] = "running"
        report["active_case"] = case["id"]
        save(report, args.output)
        cached = [
            (path, saved) for path, saved in reuse
            if any(row["engine"] == case["engine"] and row["config"] == expected for row in saved["rows"])
        ]
        if len(cached) > 1:
            raise ValueError(f"ambiguous reusable results for {case['id']}")
        if cached:
            path, saved = cached[0]
            row = append_result(report, saved, case, expected)
            case["reused_from"] = str(path.resolve())
        else:
            directory = (args.output / "cases" / case["id"]).resolve()
            log_path = (args.output / f"{case['id']}.log").resolve()
            command = [
                sys.executable, str(playback.ROOT / "playback.py"),
                "--engines", case["engine"], "--users", str(case["users"]),
                "--warmup", str(Decimal(args.warmup) / 1000),
                "--seconds", str(Decimal(args.seconds) / 1000),
                "--per-user-rate", str(Decimal(args.per_user_rate) / 1000),
                "--group-size", str(args.group_size),
                "--drain", "1", "--repeats", "1", "--output", str(directory),
            ]
            if args.cpu is not None:
                command.extend(["--cpu", str(args.cpu)])
            if args.verification_timeout is not None:
                command.extend(["--verification-timeout", str(args.verification_timeout)])
            if args.memory_max is not None:
                command.extend(["--memory-max", args.memory_max])
            if args.verify_memory_max is not None:
                command.extend(["--verify-memory-max", args.verify_memory_max])
            case.update(command=command, output=str(directory), log=str(log_path))
            save(report, args.output)
            print(f"START {case['id']}: one full verification + one timed repetition", flush=True)
            with log_path.open("w") as log:
                completed = subprocess.run(command, stdout=log, stderr=subprocess.STDOUT, check=False)
            case["returncode"] = completed.returncode
            comparison = directory / "comparison.json"
            if comparison.exists():
                row = append_result(report, json.loads(comparison.read_text()), case, expected)
                if completed.returncode != 0 and row["error"] is None:
                    raise ValueError(f"{case['id']} exited {completed.returncode} without a reported engine error")
            elif completed.returncode == 0:
                raise ValueError(f"successful case without a report: {case['id']}")
            else:
                text = log_path.read_text()
                reason = (
                    "verification memory cap" if "verification memory cap" in text
                    else "timed-run memory cap" if "timed run exceeded" in text
                    else "KeyCap" if "KeyCap" in text
                    else "RVM execution timer" if "Execution exceeded time limit" in text
                    else "verification timeout" if "timed out" in text
                    else "verification/process error (see log)"
                )
                case.update(status="unmeasured_error", result="ERROR", reason=reason)
                report["failures"].append({
                    "engine": case["engine"], "users": case["users"],
                    "reason": reason, "log": str(log_path),
                })
                print(f"ERROR {case['id']}: {reason}; no throughput measurement; log: {log_path}",
                      file=sys.stderr, flush=True)
        save(report, args.output)
        detail = ""
        if "completion_ratio" in case:
            detail = (
                f" ({case['achieved_per_second']:.0f}/{case['offered_per_second']:.0f} calls/s,"
                f" {100 * case['completion_ratio']:.2f}% in window"
            )
            if "engine_state_rss_mib" in case:
                detail += (
                    f"; peak RSS {case['peak_rss_mib']:.0f} MiB,"
                    f" engine state {max(0.0, case['engine_state_rss_mib']):.0f} MiB"
                )
            detail += ")"
        elif case.get("reason"):
            detail = f" ({case['reason']})"
        print(f"FINISH {case['id']}: {case['result']}{detail}", flush=True)
    if playback.fingerprints(engines) != sources:
        raise ValueError("benchmark sources changed during the final case")
    report["active_case"] = None
    had_error = any(case["result"] == "ERROR" for case in report["cases"])
    report["campaign_status"] = "completed_with_errors" if had_error else "completed"
    save(report, args.output)
    print(args.output / "comparison.json", flush=True)
    return 1 if had_error else 0


if __name__ == "__main__":
    try:
        sys.exit(main())
    except (OSError, ValueError, KeyError, subprocess.SubprocessError) as error:
        print(f"selected playback cases failed: {error}", file=sys.stderr)
        sys.exit(1)
