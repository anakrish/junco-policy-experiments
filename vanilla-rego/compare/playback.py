#!/usr/bin/env python3
"""Run isolated Junco/RVM/TLDR playback sweeps; write raw reports and SVGs."""

import argparse
from datetime import datetime, timezone
from decimal import Decimal, InvalidOperation
import hashlib
from html import escape
import json
import math
import os
from pathlib import Path
import platform
import resource
import statistics
import subprocess
import sys

ROOT = Path(__file__).resolve().parent
WORKLOAD = "release-approval-grouped-playback-v4"
INPUT_MODE = "prepared-native-events-v1"
ENGINES = ("junco", "rego", "tldr", "dogwood")
STYLES = {
    "junco": ("Junco", "#8b00ca"),
    "rego": ("Regorus RVM", "#008b8b"),
    "tldr": ("TLDR", "#d66b00"),
    "dogwood": ("Dogwood", "#2563eb"),
}
DEPS = ROOT / ".deps"
# Keep in sync with fetch_deps.sh and the adapters' Cargo.toml paths.
PINS = {
    "tldr": ("https://github.com/anakrish/tldr.git", "aff2a8cb728d27f624b3087543a8d6e6d499a63b"),
    "regorus-optional-vstd": (
        "https://github.com/anakrish/regorus.git", "a952f1ddd0a24a7729867cd2bcbc927a4873c833",
    ),
    "dogwood-local-engine": (
        "https://github.com/dogwood-policy/dogwood-local-engine.git",
        "263d9f1fedaa99261d19a07aece1d5d267863d99",
    ),
}
LOCAL_REPOS = {
    "tldr": DEPS / f"tldr-{PINS['tldr'][1][:12]}" / "tldr",
    "regorus-optional-vstd": DEPS / f"tldr-{PINS['tldr'][1][:12]}" / "regorus-optional-vstd",
    "dogwood-local-engine": (
        DEPS / f"dogwood-{PINS['dogwood-local-engine'][1][:12]}" / "dogwood-local-engine"
    ),
}
SOURCES = (
    "playback.py", "src/playback.rs", "src/lib.rs", "Cargo.toml", "Cargo.lock",
    "junco/src/lib.rs", "junco/src/bin/playback.rs", "junco/Cargo.toml", "junco/Cargo.lock",
    "rego/src/lib.rs", "rego/src/bin/playback.rs", "rego/Cargo.toml", "rego/Cargo.lock",
    "../src/lib.rs", "../Cargo.toml", "../Cargo.lock",
    "../policies/junco_release_approval.rego",
)


def positive_int(value):
    number = int(value)
    if number <= 0:
        raise argparse.ArgumentTypeError("must be a positive integer")
    return number


def scaled_decimal(value, scale, allow_zero=False):
    try:
        number = Decimal(value) * scale
        if (
            not number.is_finite()
            or number < 0
            or (not allow_zero and number == 0)
            or number != number.to_integral_value()
        ):
            raise ValueError
        return int(number)
    except (InvalidOperation, ValueError):
        raise argparse.ArgumentTypeError(
            "must be finite, positive, and have at most three decimal places"
            + (" (zero is also allowed)" if allow_zero else "")
        ) from None


def git_output(path, *arguments):
    return subprocess.check_output(
        ["git", "-C", str(path), *arguments], text=True,
    ).strip()


def repositories(engines):
    names = []
    if "tldr" in engines:
        names.extend(("tldr", "regorus-optional-vstd"))
    if "dogwood" in engines:
        names.append("dogwood-local-engine")
    return names


def check_pins(engines):
    """Refuse a checkout that is missing, dirty, or not at its pinned revision."""
    for name in repositories(engines):
        path = LOCAL_REPOS[name]
        url, revision = PINS[name]
        hint = f"run {ROOT / 'fetch_deps.sh'}"
        if not (path / ".git").exists():
            raise ValueError(f"{name} checkout missing at {path}; {hint}")
        actual = (
            git_output(path, "rev-parse", "HEAD"),
            git_output(path, "remote", "get-url", "origin"),
            git_output(path, "status", "--porcelain"),
        )
        if actual != (revision, url, ""):
            raise ValueError(
                f"{name} at {path} is {actual[0]} from {actual[1]} "
                f"({'dirty' if actual[2] else 'clean'}); expected clean {revision} from {url}; {hint}"
            )


def provenance(engines):
    check_pins(engines)
    return {
        name: {
            "path": str(path),
            "revision": git_output(path, "rev-parse", "HEAD"),
            "origin": git_output(path, "remote", "get-url", "origin"),
            "status": git_output(path, "status", "--short"),
        }
        for name in repositories(engines)
        for path in (LOCAL_REPOS[name],)
    }


def fingerprints(engines):
    check_pins(engines)
    sources = {
        name: hashlib.sha256((ROOT / name).read_bytes()).hexdigest()
        for name in SOURCES
    }
    for engine in ("tldr", "dogwood"):
        if engine in engines:
            for name in ("Cargo.toml", "Cargo.lock", "src/lib.rs", "src/bin/playback.rs"):
                sources[f"{engine}/{name}"] = hashlib.sha256((ROOT / engine / name).read_bytes()).hexdigest()
    for name in repositories(engines):
        path = LOCAL_REPOS[name]
        sources[f"external/{name}/HEAD"] = git_output(path, "rev-parse", "HEAD")
        files = git_output(
            path, "ls-files", "-z", "--cached", "--others", "--exclude-standard",
            "--", "*.rs", "*Cargo.toml", "*Cargo.lock", ".cargo/*",
        ).split("\0")
        for file in files:
            if file:
                sources[f"external/{name}/{file}"] = hashlib.sha256((path / file).read_bytes()).hexdigest()
    return sources


def arrivals_before(config, ms):
    rate = config["users"] * config["per_user_millihz"]
    return (ms * rate + 999_999) // 1_000_000


def offered_calls(config):
    return (
        arrivals_before(config, config["warmup_ms"] + config["measurement_ms"])
        - arrivals_before(config, config["warmup_ms"])
    )


def validate_conformance(report, config, events):
    if report["config"] != config or report["workload"] != WORKLOAD:
        raise ValueError("full replay has a different configuration or workload")
    if report["input_mode"] != INPUT_MODE:
        raise ValueError("full replay uses a different input preparation mode")
    if report["events"] != events or report["allowed"] + report["denied"] != events:
        raise ValueError("full replay did not check the entire dataset")
    for field in ("dataset_sha256", "outcome_sha256", "reference_outcome_sha256", "accepted_history_sha256"):
        digest = report[field]
        if len(digest) != 64 or any(char not in "0123456789abcdef" for char in digest):
            raise ValueError(f"invalid full replay digest: {field}")
    if report["outcome_sha256"] != report["reference_outcome_sha256"]:
        raise ValueError("full replay outcomes disagree with the independent reference")


def match_conformance(junco, rego):
    for field in (
        "workload", "input_mode", "junco_rev", "regorus_rev", "config", "events", "allowed", "denied",
        "dataset_sha256", "outcome_sha256", "reference_outcome_sha256", "accepted_history_sha256",
    ):
        if junco[field] != rego[field]:
            raise ValueError(f"full replay engines disagree: {field}")


def engine_command(engine, arguments, cpu, memory_max=None, events_path=None):
    command = [str(ROOT / engine / "target/release/playback"), *map(str, arguments)]
    if cpu is not None:
        command = ["taskset", "--cpu-list", str(cpu), *command]
    if memory_max is None:
        return command
    # The scope caps only this process (no swap), so the OOM killer can only pick
    # it. The wrapper shell outlives it to save memory.events, which records
    # whether the cap was hit.
    return [
        "systemd-run", "--user", "--scope", "--quiet",
        "-p", f"MemoryMax={memory_max}", "-p", "MemorySwapMax=0", "-p", "OOMPolicy=continue", "--",
        "bash", "-c",
        'cg=$(cut -d : -f 3 /proc/self/cgroup); "${@:2}"; rc=$?; '
        'cp "/sys/fs/cgroup$cg/memory.events" "$1"; exit $rc',
        "_", str(events_path), *command,
    ]


def oom_killed(events_path):
    if events_path is None or not events_path.exists():
        return False
    counters = dict(line.split() for line in events_path.read_text().splitlines() if line.strip())
    return int(counters.get("oom_kill", 0)) > 0


def verify_engines(config, events, directory, order, env, cpu, timeout, memory_max=None):
    directory.mkdir(parents=True)
    config_path = directory / "config.json"
    config_path.write_text(json.dumps(config, sort_keys=True))
    paired = {}
    for engine in order:
        result_path = directory / f"{engine}.json"
        events_path = directory / f"{engine}.memory.events" if memory_max else None
        completed = subprocess.run(
            engine_command(engine, ["--verify", config_path, result_path, events], cpu,
                           memory_max, events_path),
            env=env, timeout=timeout, check=memory_max is None,
        )
        if memory_max is not None:
            if oom_killed(events_path):
                raise ValueError(
                    f"{engine} full replay exceeded the {memory_max} verification memory cap "
                    f"(engine plus independent oracle; see {events_path})"
                )
            if completed.returncode != 0:
                raise subprocess.CalledProcessError(completed.returncode, completed.args)
        paired[engine] = json.loads(result_path.read_text())
        validate_conformance(paired[engine], config, events)
    baseline = paired[order[0]]
    for engine in order[1:]:
        match_conformance(baseline, paired[engine])
    print(
        f'Full replay verified: {config["users"]} users, {events} events, {", ".join(order)} + reference; '
        f'SHA-256 {baseline["dataset_sha256"]}', flush=True,
    )
    return {
        "scope": "capacity-common-prefix" if config["capacity"] else "complete-offered-dataset",
        "reports": paired,
    }


def validate_report(report, config):
    if report["config"] != config or report["workload"] != WORKLOAD:
        raise ValueError("engine report has a different configuration or workload")
    if report["input_mode"] != INPUT_MODE:
        raise ValueError("engine report uses a different input preparation mode")
    if not config["capacity"] and report["offered"] != offered_calls(config):
        raise ValueError("engine report has a different offered call count")
    completed = report["completed_including_drain"]
    if (
        report["allowed"] + report["denied"] != completed
        or report["latency"]["count"] != completed
        or report["service"]["count"] != completed
        or not 0 <= report["completed_in_window"] <= completed <= report["offered"]
        or report["processed"] < completed
    ):
        raise ValueError("inconsistent completed call counts")
    if not config["capacity"] and report["processed"] > arrivals_before(
        config, config["warmup_ms"] + config["measurement_ms"]
    ):
        raise ValueError("processed calls exceed the offered dataset")
    for metric in ("latency", "service"):
        values = [report[metric][key] for key in ("mean_us", "p50_us", "p95_us", "p99_us", "max_us")]
        if any(not math.isfinite(value) or value < 0 for value in values):
            raise ValueError("invalid latency measurement")
    expected_rate = report["completed_in_window"] * 1000 / config["measurement_ms"]
    if not math.isclose(report["achieved_per_second"], expected_rate):
        raise ValueError("throughput includes work outside the measurement window")
    if config["capacity"]:
        if report["sustained"] is not None or report["offered_per_second"] is not None:
            raise ValueError("unpaced capacity cannot claim paced sustainability")
    else:
        expected_pass = (
            report["error"] is None
            and report["offered"] > 0
            and report["completed_in_window"] / report["offered"] >= config["min_completion_ratio"]
            and report["latency"]["p99_us"] <= config["max_p99_ms"] * 1000
            and report["backlog_end"] <= report["backlog_start"] + 1
        )
        if report["sustained"] != expected_pass:
            raise ValueError("sustainability verdict disagrees with configured criteria")


def summarize(rows):
    groups = {}
    for row in rows:
        config = row["config"]
        groups.setdefault((config["capacity"], config["users"], row["engine"]), []).append(row)
    summary = []
    for (capacity, users, engine), runs in sorted(groups.items()):
        valid = [run for run in runs if run["error"] is None]
        summary.append({
            "mode": "capacity" if capacity else "paced",
            "users": users,
            "engine": engine,
            "repetitions": len(runs),
            "valid_repetitions": len(valid),
            "offered_per_second": runs[0]["offered_per_second"],
            "median_achieved_per_second": statistics.median(
                run["achieved_per_second"] for run in valid
            ) if valid else None,
            "min_achieved_per_second": min(
                (run["achieved_per_second"] for run in valid), default=None
            ),
            "max_achieved_per_second": max(
                (run["achieved_per_second"] for run in valid), default=None
            ),
            "all_sustained": all(run["sustained"] for run in runs) if not capacity else None,
        })
    return summary


def plot(summary, mode, path):
    points = [row for row in summary if row["mode"] == mode]
    if not points:
        return
    positive = [
        row[key] for row in points
        for key in ("offered_per_second", "min_achieved_per_second", "max_achieved_per_second")
        if row[key] is not None and row[key] > 0
    ]
    xlo = math.floor(math.log2(min(row["users"] for row in points)))
    xhi = max(xlo + 1, math.ceil(math.log2(max(row["users"] for row in points))))
    ylo = math.floor(math.log2(min(positive))) if positive else 0
    yhi = max(ylo + 1, math.ceil(math.log2(max(positive)))) if positive else 1

    def x(value):
        return 95 + (math.log2(value) - xlo) / (xhi - xlo) * 750

    def y(value):
        return 460 - ((math.log2(value) if value > 0 else ylo) - ylo) / (yhi - ylo) * 390

    svg = [
        '<svg xmlns="http://www.w3.org/2000/svg" width="920" height="570" viewBox="0 0 920 570">',
        '<rect width="920" height="570" fill="white"/>',
        '<g font-family="sans-serif" font-size="12" fill="#222">',
        f'<text x="95" y="25" font-size="17">{escape(WORKLOAD)} -- {mode}, prepared inputs</text>',
        '<text x="95" y="48">Median throughput; bars: repeat min-max.</text>',
    ]
    for exponent in range(xlo, xhi + 1, max(1, (xhi - xlo) // 12)):
        position = x(2**exponent)
        svg.extend([
            f'<path d="M{position},70 V460" stroke="#ddd"/>',
            f'<text x="{position}" y="482" text-anchor="middle">{2**exponent:g}</text>',
        ])
    for exponent in range(ylo, yhi + 1, max(1, (yhi - ylo) // 10)):
        position = y(2**exponent)
        svg.extend([
            f'<path d="M95,{position} H845" stroke="#ddd"/>',
            f'<text x="85" y="{position + 4}" text-anchor="end">{2**exponent:g}</text>',
        ])
    svg.extend([
        '<path d="M95,70 V460 H845" fill="none" stroke="#222"/>',
        '<text x="470" y="515" text-anchor="middle">Concurrent logical playback agents (log2)</text>',
        '<text transform="translate(22,270) rotate(-90)" text-anchor="middle">Judged calls/second (log2)</text>',
    ])
    if mode == "paced":
        offered = sorted({(row["users"], row["offered_per_second"]) for row in points})
        coordinates = " ".join(f"{x(users)},{y(rate)}" for users, rate in offered if rate > 0)
        svg.append(f'<polyline points="{coordinates}" fill="none" stroke="#555" stroke-dasharray="5 5"/>')
    svg.extend([
        '<path d="M95,60 h24" stroke="#8b00ca" stroke-width="2"/>',
        '<circle cx="107" cy="60" r="4" fill="#8b00ca"/>',
        '<text x="125" y="64">achieved</text>',
    ])
    if mode == "paced":
        svg.extend([
            '<path d="M95,78 h24" stroke="#555" stroke-dasharray="5 5" stroke-width="2"/>',
            '<text x="125" y="82">offered</text>',
        ])
    svg.extend([
        '<path d="M95,96 l12,12 m-12,0 l12,-12" stroke="#2aa9e0" stroke-width="2"/>',
        '<text x="125" y="100">failed step</text>',
    ])
    selected = [engine for engine in ENGINES if any(row["engine"] == engine for row in points)]
    for engine in selected:
        _, color = STYLES[engine]
        runs = sorted((row for row in points if row["engine"] == engine), key=lambda row: row["users"])
        coordinates = " ".join(
            f'{x(row["users"])},{y(row["median_achieved_per_second"])}'
            for row in runs if row["median_achieved_per_second"] is not None
        )
        svg.append(f'<polyline points="{coordinates}" fill="none" stroke="{color}" stroke-width="2"/>')
        for row in runs:
            px = x(row["users"])
            py = y(row["median_achieved_per_second"] or 0)
            if row["valid_repetitions"]:
                svg.append(
                    f'<path d="M{px},{y(row["min_achieved_per_second"])} '
                    f'V{y(row["max_achieved_per_second"])}" stroke="{color}" stroke-width="3"/>'
                )
            failed = row["valid_repetitions"] < row["repetitions"] or row["all_sustained"] is False
            if failed:
                svg.append(
                    f'<path d="M{px-6},{py-6} l12,12 m-12,0 l12,-12" stroke="{color}" stroke-width="2"/>'
                )
            else:
                svg.append(f'<circle cx="{px}" cy="{py}" r="4" fill="{color}"/>')
    for index, engine in enumerate(selected):
        label, color = STYLES[engine]
        svg.append(f'<text x="{95 + index * 140}" y="540" fill="{color}">{label}</text>')
    svg.append('</g></svg>')
    path.write_text("\n".join(svg) + "\n")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--engines", nargs="+", choices=ENGINES, default=["junco", "rego"],
                        help="selected engines (default: junco rego; TLDR/Dogwood need fetch_deps.sh)")
    parser.add_argument("--users", nargs="+", type=positive_int,
                        default=[250, 500, 1000, 2000, 4000, 5000, 6000, 7000, 8000])
    parser.add_argument("--group-size", type=positive_int, default=17,
                        help="interleaved users per group (default: 17)")
    parser.add_argument("--per-user-rate", type=lambda value: scaled_decimal(value, 1000), default=930,
                        help="calls/user/second (default: 0.93; precision: 0.001)")
    parser.add_argument("--warmup", type=lambda value: scaled_decimal(value, 1000, True), default=30_000,
                        help="warmup seconds (default: 30)")
    parser.add_argument("--seconds", type=lambda value: scaled_decimal(value, 1000), default=120_000,
                        help="measurement seconds (default: 120)")
    parser.add_argument("--drain", type=lambda value: scaled_decimal(value, 1000, True), default=1000,
                        help="maximum post-window drain seconds (default: 1)")
    parser.add_argument("--repeats", type=positive_int, default=5)
    parser.add_argument("--max-p99-ms", type=positive_int, default=100)
    parser.add_argument("--min-completion-ratio", type=float, default=0.99)
    parser.add_argument("--mode", choices=("paced", "capacity", "both"), default="paced")
    parser.add_argument("--order", choices=tuple(f"{engine}-first" for engine in ENGINES),
                        help="initial first engine; subsequent runs rotate all selected engines")
    parser.add_argument("--cpu", type=int, help="pin each single-thread engine process using taskset")
    parser.add_argument("--verification-timeout", type=positive_int,
                        help="optional full-replay timeout in seconds (default: no wall-time cap)")
    parser.add_argument("--memory-max",
                        help="systemd MemoryMax for each timed engine process, e.g. 2G (default: none)")
    parser.add_argument("--verify-memory-max",
                        help="systemd MemoryMax for each full-replay process, including the "
                             "independent oracle (default: none)")
    parser.add_argument("--output", type=Path, help="new output directory (must not already exist)")
    args = parser.parse_args()
    if len(set(args.engines)) != len(args.engines):
        parser.error("--engines must select distinct engines")
    first = args.order.removesuffix("-first") if args.order else args.engines[0]
    if first not in args.engines:
        parser.error("--order must name a selected engine")
    if not 0 < args.min_completion_ratio <= 1:
        parser.error("--min-completion-ratio must be in (0, 1]")
    if len(set(args.users)) != len(args.users) or max(args.users) > 2**32 - 1:
        parser.error("--users must be distinct positive u32 values")
    if args.per_user_rate > 2**32 - 1:
        parser.error("--per-user-rate exceeds the driver's u32 millihertz range")
    if args.group_size > 2**32 - 1:
        parser.error("--group-size exceeds the driver's u32 range")
    if args.cpu is not None and args.cpu not in os.sched_getaffinity(0):
        parser.error("--cpu must be in this process's allowed CPU set")

    output = args.output or ROOT / "target/playback" / datetime.now(timezone.utc).strftime("%Y%m%dT%H%M%S%fZ")
    output.mkdir(parents=True, exist_ok=False)
    sources = fingerprints(args.engines)
    local_provenance = provenance(args.engines)
    env = os.environ.copy()
    env.setdefault("CARGO_BUILD_JOBS", "2")
    for engine in args.engines:
        subprocess.run(
            ["cargo", "+1.98.1", "build", "--locked", "--release", "--manifest-path",
             str(ROOT / engine / "Cargo.toml"), "--target-dir", str(ROOT / engine / "target"),
             "--bin", "playback"],
            check=True, env=env,
        )
    report = {
        "workload": WORKLOAD,
        "input_mode": INPUT_MODE,
        "started_at": datetime.now(timezone.utc).isoformat(),
        "host": {"platform": platform.platform(), "logical_cpus": os.cpu_count(),
                 "allowed_cpus": sorted(os.sched_getaffinity(0)), "requested_cpu": args.cpu},
        "source_sha256": sources,
        "local_repositories": local_provenance,
        "arguments": {key: str(value) if isinstance(value, Path) else value for key, value in vars(args).items()},
        "rows": [],
        "conformance": {},
    }
    modes = ("paced", "capacity") if args.mode == "both" else (args.mode,)
    pair = 0
    initial = [first, *(engine for engine in args.engines if engine != first)]
    had_error = False
    print("\nMode | Users | Repeat | Engine | Offered/s | Achieved/s | p99 ms | Backlog end | Result", flush=True)
    for mode in modes:
        for users in args.users:
            for repeat in range(1, args.repeats + 1):
                config = {
                    "users": users, "per_user_millihz": args.per_user_rate,
                    "group_size": args.group_size,
                    "warmup_ms": args.warmup, "measurement_ms": args.seconds,
                    "drain_ms": args.drain, "max_p99_ms": args.max_p99_ms,
                    "min_completion_ratio": args.min_completion_ratio,
                    "capacity": mode == "capacity",
                }
                if mode == "paced" and offered_calls(config) == 0:
                    raise ValueError("measurement contains no offered calls; increase duration or rate")
                directory = output / f"{mode}-{users}-{repeat}"
                directory.mkdir()
                config_path = directory / "config.json"
                config_bytes = json.dumps(config, sort_keys=True).encode()
                config_path.write_bytes(config_bytes)
                offset = pair % len(initial)
                order = initial[offset:] + initial[:offset]
                pair += 1
                paired = {}
                conformance_id = f"{mode}-{users}"
                if mode == "paced" and conformance_id not in report["conformance"]:
                    events = arrivals_before(config, args.warmup + args.seconds)
                    report["conformance"][conformance_id] = verify_engines(
                        config, events, output / "conformance" / conformance_id,
                        order, env, args.cpu, args.verification_timeout, args.verify_memory_max,
                    )
                for engine in order:
                    if config_path.read_bytes() != config_bytes or fingerprints(args.engines) != sources:
                        raise ValueError("benchmark configuration or sources changed before measurement")
                    result_path = directory / f"{engine}.json"
                    cpu_before = resource.getrusage(resource.RUSAGE_CHILDREN)
                    events_path = directory / f"{engine}.memory.events" if args.memory_max else None
                    completed = subprocess.run(
                        engine_command(engine, [config_path, result_path], args.cpu,
                                       args.memory_max, events_path), env=env,
                        timeout=(args.warmup + args.seconds + args.drain) / 1000 + 30,
                        check=False,
                    )
                    cpu_after = resource.getrusage(resource.RUSAGE_CHILDREN)
                    if oom_killed(events_path):
                        raise ValueError(
                            f"{engine} timed run exceeded the {args.memory_max} memory cap (see {events_path})"
                        )
                    row = json.loads(result_path.read_text())
                    validate_report(row, config)
                    if completed.returncode != 0 and row["error"] is None:
                        raise ValueError(f"{engine} exited {completed.returncode} without a reported evaluation error")
                    row.update({
                        "engine": engine, "repeat": repeat, "order": list(order),
                        "memory_max": args.memory_max,
                        "cpu_seconds": (cpu_after.ru_utime + cpu_after.ru_stime
                                        - cpu_before.ru_utime - cpu_before.ru_stime),
                    })
                    paired[engine] = row
                    if config_path.read_bytes() != config_bytes or fingerprints(args.engines) != sources:
                        raise ValueError("benchmark configuration or sources changed during the sweep")
                    had_error |= row["error"] is not None
                    status = "ERROR" if row["error"] else (
                        "PASS" if row["sustained"] else "FAIL" if mode == "paced" else "UNPACED"
                    )
                    offered = f'{row["offered_per_second"]:.1f}' if mode == "paced" else "-"
                    print(
                        f'{mode} | {users} | {repeat} | {engine} | {offered} | '
                        f'{row["achieved_per_second"]:.1f} | {row["latency"]["p99_us"]/1000:.3f} | '
                        f'{row["backlog_end"]} | {status}', flush=True,
                    )
                    if row["error"]:
                        print(f'{engine}: {row["error"]}', file=sys.stderr)
                for field in ("workload", "input_mode", "junco_rev", "regorus_rev", "config"):
                    if any(paired[engine][field] != paired[order[0]][field] for engine in order[1:]):
                        raise ValueError(f"unmatched engine reports: {field}")
                if mode == "capacity":
                    conformance_id = f"{mode}-{users}-{repeat}"
                    events = max(row["processed"] for row in paired.values())
                    report["conformance"][conformance_id] = verify_engines(
                        config, events, output / "conformance" / conformance_id,
                        order, env, args.cpu, args.verification_timeout, args.verify_memory_max,
                    )
                if fingerprints(args.engines) != sources:
                    raise ValueError("benchmark sources changed during full replay")
                for engine in order:
                    paired[engine]["conformance_id"] = conformance_id
                    report["rows"].append(paired[engine])
                report["summary"] = summarize(report["rows"])
                (output / "comparison.json").write_text(json.dumps(report, indent=2) + "\n")
    for mode in modes:
        plot(report["summary"], mode, output / f"{mode}.svg")
    print(f"\nSaved raw runs, comparison.json, and SVG plots under {output}")
    return 1 if had_error else 0


if __name__ == "__main__":
    try:
        sys.exit(main())
    except (OSError, ValueError, subprocess.SubprocessError) as error:
        print(f"playback benchmark failed: {error}", file=sys.stderr)
        sys.exit(1)
