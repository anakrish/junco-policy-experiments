#!/usr/bin/env python3
"""Render one PNG with throughput, diagnostics, and boundary table."""

import argparse
import json
from pathlib import Path

import matplotlib.pyplot as plt

import playback
import plot_playback


def _throughput_points(report):
    rows = [row for row in report.get("rows", []) if not row["config"]["capacity"]]
    return [point for point in playback.summarize(rows) if point["mode"] == "paced"]


def _label_users(ax, users, values, color):
    for index, (count, value) in enumerate(zip(users, values)):
        if value is None:
            continue
        label = f"{count / 1000:g}K" if count >= 1000 else str(count)
        first = index % 2 == 0
        ax.annotate(
            label, xy=(count, value),
            xytext=(-8, 0) if first else (8, 0), textcoords="offset points",
            ha="right" if first else "left", va="center",
            color=color, fontsize=9,
        )


def _boundary_rows(report):
    indexed = {
        (row["engine"], row["config"]["users"]): row
        for row in report.get("rows", [])
        if not row["config"]["capacity"]
    }
    rows = []
    for engine in playback.ENGINES:
        cases = sorted(
            [case for case in report.get("cases", []) if case.get("engine") == engine],
            key=lambda case: case["users"],
        )
        if not cases:
            users = sorted({user for name, user in indexed if name == engine})
            cases = [{"engine": engine, "users": user, "result": "MEASURED"} for user in users]
        for case in cases:
            row = indexed.get((engine, case["users"]))
            status = case.get("result") or ("MEASURED" if row else "ERROR")
            if row:
                completion = 100 * row["completed_in_window"] / row["offered"]
                observation = "pass" if status == "PASS" else "throughput shortfall"
                if row["error"] is not None:
                    observation = "engine error"
                rows.append([
                    playback.STYLES[engine][0],
                    str(case["users"]),
                    status,
                    f'{row["offered_per_second"]:.1f}',
                    f'{row["achieved_per_second"]:.1f}',
                    f"{completion:.3f}%",
                    f'{row["latency"]["p99_us"] / 1000:.3f}',
                    observation,
                ])
            else:
                rows.append([
                    playback.STYLES[engine][0],
                    str(case["users"]),
                    status,
                    "-",
                    "-",
                    "-",
                    "-",
                    case.get("reason", "engine error"),
                ])
    return rows


def render(report, output):
    throughput = _throughput_points(report)
    diagnostic, failures = plot_playback.summarize(report)
    completion_target, latency_target = plot_playback.targets(report)
    fig = plt.figure(figsize=(16, 11), constrained_layout=True)
    grid = fig.add_gridspec(3, 2, height_ratios=(2.0, 2.0, 1.8))
    ax_throughput = fig.add_subplot(grid[0:2, 0])
    right = grid[0:2, 1].subgridspec(2, 1, hspace=0.12)
    ax_completion = fig.add_subplot(right[0, 0])
    ax_p99 = fig.add_subplot(right[1, 0], sharex=ax_completion)
    ax_table = fig.add_subplot(grid[2, :])
    fig.suptitle("Playback boundary contrast", fontsize=18)

    offered = {}
    for row in report["rows"]:
        if not row["config"]["capacity"]:
            offered[row["config"]["users"]] = row["offered_per_second"]
    if offered:
        values = sorted(offered.items())
        ax_throughput.plot(
            [x for x, _ in values], [y for _, y in values],
            linestyle="--", color="#555", label="offered",
        )
    for engine in playback.ENGINES:
        label, color = playback.STYLES[engine]
        points = sorted([point for point in throughput if point["engine"] == engine], key=lambda p: p["users"])
        if not points:
            continue
        x = [point["users"] for point in points]
        y = [point["median_achieved_per_second"] for point in points]
        ymin = [point["min_achieved_per_second"] for point in points]
        ymax = [point["max_achieved_per_second"] for point in points]
        ax_throughput.plot(x, y, marker="o", color=color, label=f"{label} achieved")
        _label_users(ax_throughput, x, y, color)
        for px, low, high in zip(x, ymin, ymax):
            ax_throughput.vlines(px, low, high, color=color, linewidth=2)
    ax_throughput.set_xscale("log", base=2)
    ax_throughput.set_yscale("log", base=2)
    ax_throughput.set_xlabel("Concurrent users (log2)")
    ax_throughput.set_ylabel("Judged calls/s (log2)")
    ax_throughput.set_title("Throughput", pad=36 if failures else 6)
    ax_throughput.grid(True, which="both", linestyle=":", alpha=0.5)
    ax_throughput.legend(loc="upper left", fontsize=9)

    for engine in playback.ENGINES:
        label, color = playback.STYLES[engine]
        points = sorted([point for point in diagnostic if point["engine"] == engine], key=lambda p: p["users"])
        if not points:
            continue
        x = [point["users"] for point in points]
        c = [point["completion"][1] for point in points]
        cl = [point["completion"][0] for point in points]
        ch = [point["completion"][2] for point in points]
        p = [max(0.001, point["p99_ms"][1]) for point in points]
        pl = [max(0.001, point["p99_ms"][0]) for point in points]
        ph = [max(0.001, point["p99_ms"][2]) for point in points]
        ax_completion.plot(x, c, marker="o", color=color, label=label)
        _label_users(ax_completion, x, c, color)
        ax_completion.vlines(x, cl, ch, color=color, linewidth=2)
        ax_p99.plot(x, p, marker="o", color=color)
        _label_users(ax_p99, x, p, color)
        ax_p99.vlines(x, pl, ph, color=color, linewidth=2)
    ax_completion.axhline(completion_target, linestyle="--", color="#b65c00")
    ax_completion.set_ylabel("Completion (%)")
    ax_completion.set_title("Diagnostics", pad=36 if failures else 6)
    ax_completion.grid(True, which="both", linestyle=":", alpha=0.5)
    ax_completion.legend(loc="center right", fontsize=9)
    ax_completion.set_xscale("log", base=2)

    ax_p99.axhline(latency_target, linestyle="--", color="#b65c00")
    ax_p99.set_xscale("log", base=2)
    ax_p99.set_yscale("log", base=10)
    ax_p99.set_xlabel("Concurrent users (log2)")
    ax_p99.set_ylabel("p99 latency (ms)")
    ax_p99.grid(True, which="both", linestyle=":", alpha=0.5)

    for ax in (ax_throughput, ax_completion, ax_p99):
        for index, (engine, count, reason) in enumerate(failures):
            color = playback.STYLES[engine][1]
            position = 1.04 + index * 0.1
            ax.plot(
                count, position, transform=ax.get_xaxis_transform(), clip_on=False,
                marker="x", linestyle="none", color=color, markersize=10, markeredgewidth=2,
            )
            ax.annotate(
                f"{playback.STYLES[engine][0]} @ {count:,}: {reason} (unmeasured)",
                xy=(count, position), xycoords=ax.get_xaxis_transform(),
                xytext=(-10, 0), textcoords="offset points", ha="right", va="center",
                color=color, fontsize=9, annotation_clip=False,
            )

    table_rows = _boundary_rows(report)
    ax_table.axis("off")
    table = ax_table.table(
        cellText=table_rows,
        colLabels=["Engine", "Users", "Result", "Offered/s", "Achieved/s", "Completion", "p99 ms", "Observation"],
        cellLoc="left",
        loc="center",
    )
    table.auto_set_font_size(False)
    table.set_fontsize(9)
    table.scale(1, 1.4)
    for row_index, row in enumerate(table_rows, start=1):
        status = row[2]
        color = "#f3f3f3" if status == "PASS" else "#ffe9e9" if status in ("FAIL", "ERROR") else "white"
        for col in range(8):
            table[(row_index, col)].set_facecolor(color)

    try:
        fig.savefig(output, dpi=160)
    finally:
        plt.close(fig)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("report", type=Path, help="path to comparison.json")
    parser.add_argument("--output", type=Path, help="output PNG path")
    args = parser.parse_args()
    report = json.loads(args.report.read_text())
    output = args.output or args.report.with_name("contrast.png")
    render(report, output)
    print(output)


if __name__ == "__main__":
    main()
