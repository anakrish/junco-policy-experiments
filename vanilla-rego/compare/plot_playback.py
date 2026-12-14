#!/usr/bin/env python3
"""Plot paced completion percentage and p99 latency from saved playback results."""

import argparse
from html import escape
import json
import math
from pathlib import Path
import statistics
import sys
import textwrap

from playback import STYLES, plot as throughput_plot, summarize as summarize_runs, validate_report


def summarize(report):
    groups = {}
    failures = set()
    if not isinstance(report, dict) or not isinstance(report.get("rows"), list):
        raise ValueError("chart input must contain a rows array")
    if not isinstance(report.get("failures", []), list):
        raise ValueError("chart failures must be an array")
    for item in report.get("failures", []):
        if (
            not isinstance(item, dict)
            or item.get("engine") not in STYLES
            or type(item.get("users")) is not int
            or item["users"] <= 0
            or not isinstance(item.get("reason"), str)
            or not item["reason"].strip()
        ):
            raise ValueError("invalid unmeasured failure record")
        failures.add((item["engine"], item["users"], item["reason"]))
    cohort = None
    settings = None
    engine_settings = {}
    seen = set()
    for row in report["rows"]:
        try:
            config = row["config"]
            if type(config["capacity"]) is not bool:
                raise ValueError("capacity mode must be a boolean")
            if config["capacity"]:
                continue
            for key in ("users", "per_user_millihz", "measurement_ms", "max_p99_ms"):
                if type(config[key]) is not int or config[key] <= 0:
                    raise ValueError(f"{key} must be a positive integer")
            for key in ("warmup_ms", "drain_ms"):
                if type(config[key]) is not int or config[key] < 0:
                    raise ValueError(f"{key} must be a nonnegative integer")
            if (
                type(config["min_completion_ratio"]) not in (int, float)
                or not math.isfinite(config["min_completion_ratio"])
                or not 0 < config["min_completion_ratio"] <= 1
            ):
                raise ValueError("invalid minimum completion ratio")
            validate_report(row, config)
            if (
                row["engine"] not in STYLES
                or type(config["users"]) is not int
                or config["users"] <= 0
                or row["offered"] <= 0
            ):
                raise ValueError("invalid engine, user count or offered call count")
            if not math.isclose(
                row["offered_per_second"], row["offered"] * 1000 / config["measurement_ms"]
            ):
                raise ValueError("offered rate disagrees with the configuration")
        except (KeyError, TypeError) as error:
            raise ValueError(f"incomplete or invalid run report: {error}") from error
        signature = tuple(row.get(key) for key in ("workload", "input_mode", "junco_rev", "regorus_rev"))
        parameters = {key: value for key, value in config.items() if key != "users"}
        if cohort is not None and signature != cohort:
            raise ValueError("cannot combine different workloads, input modes or engine revisions")
        if settings is not None and parameters != settings:
            raise ValueError("cannot combine different rates, timings or thresholds")
        cohort, settings = signature, parameters
        native = row.get("engine_configuration")
        if row["engine"] in engine_settings and engine_settings[row["engine"]] != native:
            raise ValueError("cannot combine different configurations of the same engine")
        engine_settings[row["engine"]] = native
        if "repeat" in row:
            if type(row["repeat"]) is not int or row["repeat"] <= 0:
                raise ValueError("repetition must be a positive integer")
            identity = (row["engine"], config["users"], row["repeat"])
            if identity in seen:
                raise ValueError("duplicate engine/user/repetition result")
            seen.add(identity)
        if row["error"] is not None:
            reason = (
                "execution timeout" if "Execution exceeded time limit" in row["error"]
                else "KeyCap" if "KeyCap" in row["error"]
                else "engine error"
            )
            failures.add((row["engine"], config["users"], reason))
            continue
        groups.setdefault((row["engine"], config["users"]), []).append(row)
    if not groups and not failures:
        raise ValueError("no paced measurements or explicit failures to plot")

    def bounds(values):
        return (min(values), statistics.median(values), max(values)) if values else None

    points = []
    for (engine, users), rows in sorted(groups.items()):
        points.append({
            "engine": engine, "users": users, "repetitions": len(rows),
            "completion": bounds([
                100 * row["completed_in_window"] / row["offered"] for row in rows
            ]),
            "p99_ms": bounds([
                row["latency"]["p99_us"] / 1000 for row in rows
                if row["latency"]["count"] > 0
            ]),
        })
    reasons = {}
    for engine, users, reason in failures:
        reasons.setdefault((engine, users), set()).add(reason)
    return points, [
        (engine, users, "; ".join(sorted(messages)))
        for (engine, users), messages in sorted(reasons.items())
    ]


def targets(report):
    configs = [row["config"] for row in report["rows"] if not row["config"]["capacity"]]
    if configs:
        return configs[0]["min_completion_ratio"] * 100, configs[0]["max_p99_ms"]
    method = report.get("methodology", {})
    try:
        ratio = method["min_completion_ratio"]
        latency = method["max_p99_ms"]
    except (KeyError, TypeError) as error:
        raise ValueError("failure-only charts require the configured thresholds") from error
    if (
        type(ratio) not in (int, float) or not math.isfinite(ratio) or not 0 < ratio <= 1
        or type(latency) not in (int, float) or not math.isfinite(latency) or latency <= 0
    ):
        raise ValueError("invalid chart thresholds")
    return ratio * 100, latency


def description(report):
    configs = [row["config"] for row in report["rows"] if not row["config"]["capacity"]]
    if not configs:
        return "No completed paced measurements; markers report operational failures only."
    config = configs[0]
    counts = sorted({point["repetitions"] for point in summarize(report)[0]})
    repeats = ", ".join(map(str, counts)) or "0"
    revision = next((row.get("junco_rev") for row in report["rows"] if row.get("junco_rev")), None)
    return (
        f'{config["warmup_ms"] / 1000:g} s warmup; {config["measurement_ms"] / 1000:g} s measurement; '
        f'{config["per_user_millihz"] / 1000:g} calls/user/s; observed error-free runs/point: {repeats}.'
        + (f" Junco pin: {revision[:12]}." if revision else "")
    )


def plot(report, output):
    points, failures = summarize(report)
    completion_target, latency_target = targets(report)
    users = [point["users"] for point in points] + [item[1] for item in failures]
    xlo = math.floor(math.log2(min(users)))
    xhi = max(xlo + 1, math.ceil(math.log2(max(users))))
    latencies = [
        max(value, 0.001) for point in points if point["p99_ms"] is not None
        for value in point["p99_ms"]
    ]
    ylo = math.floor(math.log10(min([latency_target, *latencies]))) if latencies else -2
    yhi = max(ylo + 1, math.ceil(math.log10(max([latency_target, *latencies]))))

    def x(users, left):
        return left + 500 * (math.log2(users) - xlo) / (xhi - xlo)

    def y(value, metric):
        fraction = (
            value / 105 if metric == "completion"
            else (math.log10(max(value, 0.001)) - ylo) / (yhi - ylo)
        )
        return 450 - 320 * fraction

    status = report.get("campaign_status", "saved results")
    svg = [
        '<svg xmlns="http://www.w3.org/2000/svg" width="1400" height="700" viewBox="0 0 1400 700">',
        '<rect width="1400" height="700" fill="white"/>',
        '<g font-family="sans-serif" font-size="12" fill="#222">',
        f'<text x="90" y="30" font-size="20">Playback capacity and responsiveness -- {escape(status)}</text>',
        '<text x="90" y="55">Points: median across runs; bars: repeat min-max. p99 values are per-run percentiles, not a pooled percentile.</text>',
    ]
    for index, (engine, (label, color)) in enumerate(STYLES.items()):
        svg.append(f'<text x="{90 + index * 160}" y="83" fill="{color}">{escape(label)}</text>')
    for metric, left, title in (
        ("completion", 90, "Achieved / offered throughput (%)"),
        ("p99_ms", 805, "p99 scheduled-arrival-to-completion latency (ms, log10)"),
    ):
        svg.append(f'<text x="{left}" y="112" font-size="15">{title}</text>')
        for exponent in range(xlo, xhi + 1, max(1, (xhi - xlo) // 8)):
            px = x(2**exponent, left)
            svg.extend([
                f'<path d="M{px},130 V450" stroke="#ddd"/>',
                f'<text x="{px}" y="475" text-anchor="middle">{2**exponent:g}</text>',
            ])
        ticks = (0, 25, 50, 75, 100) if metric == "completion" else (
            10**exponent for exponent in range(ylo, yhi + 1)
        )
        for value in ticks:
            py = y(value, metric)
            svg.extend([
                f'<path d="M{left},{py} h500" stroke="#ddd"/>',
                f'<text x="{left - 10}" y="{py + 4}" text-anchor="end">{value:g}</text>',
            ])
        target = completion_target if metric == "completion" else latency_target
        py = y(target, metric)
        svg.extend([
            f'<path d="M{left},{py} h500" stroke="#b65c00" stroke-dasharray="6 4"/>',
            f'<text x="{left + 505}" y="{py + 4}" fill="#b65c00">{target:g}{"%" if metric == "completion" else " ms"}</text>',
            f'<path d="M{left},130 V450 h500" fill="none" stroke="#222"/>',
            f'<text x="{left + 250}" y="503" text-anchor="middle">Logical users (log2)</text>',
        ])
        for engine, (label, color) in STYLES.items():
            selected = sorted(
                (point for point in points if point["engine"] == engine and point[metric] is not None),
                key=lambda point: point["users"],
            )
            coordinates = " ".join(
                f'{x(point["users"], left)},{y(point[metric][1], metric)}' for point in selected
            )
            if selected:
                svg.append(f'<polyline points="{coordinates}" fill="none" stroke="{color}" stroke-width="2"/>')
            for point in selected:
                low, median, high = point[metric]
                px = x(point["users"], left)
                py = y(median, metric)
                title = (
                    f'{label}, {point["users"]} users, {point["repetitions"]} runs: '
                    f'{median:.5g} {"percent" if metric == "completion" else "ms"}'
                )
                svg.extend([
                    f'<path d="M{px},{y(low, metric)} V{y(high, metric)}" stroke="{color}" stroke-width="3"/>',
                    f'<circle cx="{px}" cy="{py}" r="4" fill="{color}"><title>{escape(title)}</title></circle>',
                ])
        for engine, count, reason in failures:
            px = x(count, left)
            color = STYLES[engine][1]
            svg.append(
                f'<path d="M{px},520 l-6,10 h12 Z" fill="{color}"><title>'
                f'{escape(STYLES[engine][0])}, {count} users: {escape(reason)}</title></path>'
            )
    svg.extend([
        f'<text x="90" y="565">Dashed lines: {completion_target:g}% completion and {latency_target:g} ms p99 targets.</text>',
        '<text x="90" y="588">Completion excludes post-window drain; p99 includes completed measurement calls, including drain. Unfinished calls have no latency sample.</text>',
        '<text x="90" y="611">Original strict backlog verdicts are kept in JSON, not plotted.</text>',
        '<text x="90" y="634">Triangles below axes: error/limit cases, NOT zero throughput. Successful repetitions at the same level remain plotted.</text>',
    ])
    if failures:
        descriptions = [
            f"{STYLES[engine][0]} @ {count}: {reason}" for engine, count, reason in failures
        ]
        lines = textwrap.wrap("; ".join(descriptions), width=160)
        for index, line in enumerate(lines):
            svg.append(f'<text x="90" y="{661 + index * 20}">{escape(line)}</text>')
        if len(lines) > 1:
            height = 700 + (len(lines) - 1) * 20
            svg[0] = svg[0].replace('height="700"', f'height="{height}"').replace(
                'viewBox="0 0 1400 700"', f'viewBox="0 0 1400 {height}"'
            )
            svg[1] = svg[1].replace('height="700"', f'height="{height}"')
    else:
        lines = []
    svg.append(f'<text x="90" y="{661 + len(lines) * 20}">{escape(description(report))}</text>')
    svg.append("</g></svg>")
    output.write_text("\n".join(svg) + "\n")


def plot_original(report, output):
    _, failures = summarize(report)
    rows = [row for row in report["rows"] if not row["config"]["capacity"]]
    summary = summarize_runs(rows)
    completion_only = report.get("assessment", {}).get("criterion") == "in-window-completion"
    if completion_only:
        for point in summary:
            runs = [
                row for row in rows
                if row["engine"] == point["engine"] and row["config"]["users"] == point["users"]
            ]
            point["all_sustained"] = all(
                row["error"] is None
                and row["completed_in_window"] / row["offered"] >= row["config"]["min_completion_ratio"]
                for row in runs
            )
    configs = [row["config"] for row in rows]
    rate = configs[0]["per_user_millihz"] / 1000 if configs else report.get(
        "methodology", {}
    ).get("per_user_calls_per_second")
    if failures and rate is None:
        raise ValueError("offered per-user rate is required to plot unmeasured failures")
    if rate is not None and (not math.isfinite(rate) or rate <= 0):
        raise ValueError("offered per-user rate must be finite and positive")
    for engine, users, _ in failures:
        if not any(row["engine"] == engine and row["users"] == users for row in summary):
            summary.append({
                "mode": "paced", "engine": engine, "users": users,
                "offered_per_second": users * rate,
                "median_achieved_per_second": None,
                "min_achieved_per_second": None, "max_achieved_per_second": None,
                "repetitions": 0, "valid_repetitions": 0, "all_sustained": False,
            })
    throughput_plot(summary, "paced", output)
    tested = "; ".join(
        f'{label}: {", ".join(str(users) for users in sorted({p["users"] for p in summary if p["engine"] == engine}))}'
        for engine, (label, _) in STYLES.items()
        if any(point["engine"] == engine for point in summary)
    )
    extra = textwrap.wrap("Tested users: " + tested, width=115)
    if failures:
        extra += textwrap.wrap("Operational errors: " + "; ".join(
            f"{STYLES[engine][0]} @ {users}: {reason}" for engine, users, reason in failures
        ), width=115)
    height = 630 + 20 * len(extra)
    text = output.read_text().replace('height="570"', f'height="{height}"').replace(
        'viewBox="0 0 920 570"', f'viewBox="0 0 920 {height}"'
    )
    text = text.replace(
        "-- paced, prepared inputs",
        f'-- paced ({escape(report.get("campaign_status", "saved results"))}), prepared inputs',
    )
    criterion = (
        "Crosses: configured completion threshold or engine error; latency/backlog are observations."
        if completion_only else "Crosses: original combined completion, latency and backlog verdict."
    )
    notes = [
        f'<text x="95" y="582">{escape(criterion)}</text>',
        '<text x="95" y="602">Bottom error/limit markers: no valid throughput measurement, NOT zero throughput.</text>',
        f'<text x="95" y="622">{escape(description(report))}</text>',
    ]
    notes += [
        f'<text x="95" y="{642 + index * 20}">{escape(line)}</text>'
        for index, line in enumerate(extra)
    ]
    output.write_text(text.replace("</g></svg>", "\n".join(notes) + "\n</g></svg>"))


def plot_by_engine(report, directory):
    _, failures = summarize(report)
    rows = [row for row in report["rows"] if not row["config"]["capacity"]]
    method = dict(report.get("methodology", {}))
    if rows:
        config = rows[0]["config"]
        method.update(
            min_completion_ratio=config["min_completion_ratio"], max_p99_ms=config["max_p99_ms"],
            per_user_calls_per_second=config["per_user_millihz"] / 1000,
        )
    engines = {row["engine"] for row in rows} | {engine for engine, _, _ in failures}
    for engine in sorted(engines):
        selected = dict(report, methodology=method)
        selected["rows"] = [row for row in rows if row["engine"] == engine]
        selected["failures"] = [
            item for item in report.get("failures", []) if item["engine"] == engine
        ]
        plot_original(selected, directory / f"{engine}-throughput.svg")
        plot(selected, directory / f"{engine}-capacity-and-latency.svg")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("report", type=Path, help="saved comparison.json")
    parser.add_argument("--output", type=Path, help="SVG path; default beside the report")
    parser.add_argument("--throughput-output", type=Path, help="original throughput SVG path")
    parser.add_argument("--by-engine", action="store_true",
                        help="also save separate per-engine charts beside the diagnostic SVG")
    args = parser.parse_args()
    output = args.output or args.report.parent / "capacity-and-latency.svg"
    original = args.throughput_output or args.report.parent / "throughput.svg"
    if len({output.resolve(), original.resolve(), args.report.resolve()}) != 3:
        parser.error("report input and both chart output paths must differ")
    report = json.loads(args.report.read_text())
    plot_original(report, original)
    plot(report, output)
    if args.by_engine:
        plot_by_engine(report, output.parent)
    print(original)
    print(output)


if __name__ == "__main__":
    try:
        main()
    except (OSError, ValueError) as error:
        print(f"chart generation failed: {error}", file=sys.stderr)
        sys.exit(1)
