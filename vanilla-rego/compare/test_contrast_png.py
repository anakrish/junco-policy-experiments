import json
from pathlib import Path
import tempfile
import unittest
from unittest import mock

from PIL import Image

import contrast_png
import playback
from test_playback import report


def _row(engine, users, completion=1.0, p99_ms=10.0):
    row = report()
    row["engine"] = engine
    row["config"]["users"] = users
    row["config"]["per_user_millihz"] = 930
    row["config"]["warmup_ms"] = 30000
    row["config"]["measurement_ms"] = 120000
    row["config"]["drain_ms"] = 1000
    row["offered"] = playback.offered_calls(row["config"])
    row["offered_per_second"] = row["offered"] * 1000 / row["config"]["measurement_ms"]
    row["completed_in_window"] = int(row["offered"] * completion)
    row["completed_including_drain"] = row["offered"]
    row["remaining_after_drain"] = 0
    row["processed"] = row["offered"] + row["config"]["users"] // 2
    row["achieved_per_second"] = row["completed_in_window"] * 1000 / row["config"]["measurement_ms"]
    row["allowed"] = row["completed_including_drain"] // 2
    row["denied"] = row["completed_including_drain"] - row["allowed"]
    row["latency"]["count"] = row["completed_including_drain"]
    row["service"]["count"] = row["completed_including_drain"]
    row["latency"]["p99_us"] = p99_ms * 1000
    row["sustained"] = (
        completion >= row["config"]["min_completion_ratio"]
        and p99_ms <= row["config"]["max_p99_ms"]
        and row["backlog_end"] <= row["backlog_start"] + 1
    )
    row["junco_rev"] = "ec25661c235d6237586aac408101c04dc17d7157"
    row["regorus_rev"] = "159f9143dde28a3856dd18f12765a0c75e06d355"
    row["repeat"] = 1
    row["engine_configuration"] = {"api": "TracePolicy::decide + History::push"} if engine == "junco" else {}
    return row


class ContrastPngTests(unittest.TestCase):
    def test_measured_loads_are_labeled_on_all_panels_with_log_ticks_preserved(self):
        saved = {
            "rows": [
                _row("junco", 5000), _row("junco", 6000, completion=0.71),
                _row("rego", 128000), _row("rego", 192000, completion=0.93),
                _row("tldr", 524000),
            ],
        }
        with mock.patch("matplotlib.figure.Figure.savefig", autospec=True) as save:
            contrast_png.render(saved, Path("unused.png"))
        for ax in save.call_args.args[0].axes[:3]:
            labels = {text.get_text(): text for text in ax.texts}
            self.assertTrue({"5K", "6K", "128K", "192K", "524K"} <= labels.keys())
            self.assertEqual(labels["5K"].xy[0], 5000)
            self.assertEqual(labels["6K"].xy[0], 6000)
            self.assertEqual(ax.get_xscale(), "log")

    def test_limit_markers_are_labeled_outside_measurement_axes(self):
        saved = {
            "rows": [_row("junco", 5000)],
            "failures": [{"engine": "tldr", "users": 528000, "reason": "KeyCap"}],
        }
        with mock.patch("matplotlib.figure.Figure.savefig", autospec=True) as save:
            contrast_png.render(saved, Path("unused.png"))
        figure = save.call_args.args[0]
        for ax in figure.axes[:3]:
            markers = [line for line in ax.lines if line.get_marker() == "x"]
            self.assertEqual(len(markers), 1)
            marker = markers[0]
            self.assertEqual(list(marker.get_xdata()), [528000])
            self.assertGreater(marker.get_ydata()[0], 1)
            self.assertIs(marker.get_transform(), ax.get_xaxis_transform())
            self.assertFalse(marker.get_clip_on())
            self.assertTrue(any("KeyCap (unmeasured)" in text.get_text() for text in ax.texts))

    def test_render_generates_single_png(self):
        rows = [
            _row("junco", 5000, completion=0.997, p99_ms=1800),
            _row("junco", 6000, completion=0.71, p99_ms=36000),
            _row("rego", 128000, completion=1.0, p99_ms=1.2),
            _row("rego", 192000, completion=0.93, p99_ms=8455),
            _row("tldr", 524000, completion=0.996, p99_ms=419),
        ]
        saved = {
            "rows": rows,
            "cases": [
                {"engine": "junco", "users": 5000, "result": "PASS"},
                {"engine": "junco", "users": 6000, "result": "FAIL"},
                {"engine": "rego", "users": 128000, "result": "PASS"},
                {"engine": "rego", "users": 192000, "result": "FAIL"},
                {"engine": "tldr", "users": 524000, "result": "PASS"},
                {"engine": "tldr", "users": 528000, "result": "ERROR", "reason": "KeyCap"},
            ],
            "failures": [{"engine": "tldr", "users": 528000, "reason": "KeyCap"}],
        }
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / "comparison.json"
            out = Path(directory) / "contrast.png"
            path.write_text(json.dumps(saved))
            contrast_png.render(saved, out)
            self.assertTrue(out.exists())
            with Image.open(out) as image:
                self.assertEqual(image.format, "PNG")
                self.assertGreater(image.size[0], 1000)
                self.assertGreater(image.size[1], 700)

    def test_boundary_rows_include_unmeasured_error_cases(self):
        saved = {
            "rows": [_row("junco", 5000)],
            "cases": [
                {"engine": "junco", "users": 5000, "result": "PASS"},
                {"engine": "tldr", "users": 528000, "result": "ERROR", "reason": "KeyCap"},
            ],
        }
        rows = contrast_png._boundary_rows(saved)
        tldr = next(row for row in rows if row[0] == playback.STYLES["tldr"][0])
        self.assertEqual(tldr[2], "ERROR")
        self.assertEqual(tldr[3], "-")
        self.assertEqual(tldr[7], "KeyCap")


if __name__ == "__main__":
    unittest.main()
