import copy
import tempfile
from pathlib import Path
import unittest
import xml.etree.ElementTree as ET

import plot_playback
from test_playback import report


class PlotPlaybackTests(unittest.TestCase):
    def test_per_engine_charts_include_refusal_only_engine_and_actual_counts(self):
        saved = {
            "rows": [report()],
            "failures": [{"engine": "tldr", "users": 528000, "reason": "KeyCap"}],
        }
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory)
            plot_playback.plot_by_engine(saved, path)
            for engine in ("junco", "tldr"):
                for kind in ("throughput", "capacity-and-latency"):
                    ET.parse(path / f"{engine}-{kind}.svg")
            text = (path / "tldr-throughput.svg").read_text()
            self.assertIn("TLDR: 528000", text)
            self.assertIn("KeyCap", text)
            self.assertNotIn("Junco: 2", text)

    def test_fractional_arrivals_use_actual_window_offered_rate(self):
        row = report()
        row["config"]["per_user_millihz"] = 930
        points, failures = plot_playback.summarize({"rows": [row]})
        self.assertEqual(points[0]["completion"], (100, 100, 100))
        self.assertEqual(failures, [])

    def test_error_only_and_preflight_only_reports_generate_both_charts(self):
        row = report()
        row.update(error="KeyCap", sustained=False)
        examples = [
            {"rows": [row]},
            {
                "rows": [],
                "failures": [{"engine": "tldr", "users": 528000, "reason": "KeyCap"}],
                "methodology": {
                    "per_user_calls_per_second": 0.93,
                    "min_completion_ratio": 0.99, "max_p99_ms": 100,
                },
            },
        ]
        for saved in examples:
            with self.subTest(saved=saved), tempfile.TemporaryDirectory() as directory:
                for name, plot in (
                    ("original", plot_playback.plot_original), ("diagnostic", plot_playback.plot),
                ):
                    path = Path(directory) / f"{name}.svg"
                    plot(saved, path)
                    ET.parse(path)
                    self.assertIn("NOT zero throughput", path.read_text())
                self.assertEqual(plot_playback.summarize(saved)[0], [])

    def test_mixed_cohorts_and_duplicate_repetitions_are_rejected(self):
        for field, value, message in (
            ("junco_rev", "different", "revisions"),
            ("engine_configuration", {"api": "different"}, "configurations"),
            ("repeat", 1, "duplicate"),
        ):
            first = report()
            second = copy.deepcopy(first)
            if field == "repeat":
                first[field] = value
            second[field] = value
            with self.subTest(field=field), self.assertRaisesRegex(ValueError, message):
                plot_playback.summarize({"rows": [first, second]})
        first = report()
        second = copy.deepcopy(first)
        second["config"]["drain_ms"] += 1
        with self.assertRaisesRegex(ValueError, "timings"):
            plot_playback.summarize({"rows": [first, second]})

    def test_thresholds_come_from_saved_configuration(self):
        row = report()
        row["config"].update(min_completion_ratio=0.95, max_p99_ms=250)
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / "plot.svg"
            plot_playback.plot({"rows": [row]}, path)
            self.assertIn("95% completion and 250 ms", path.read_text())
            self.assertIn("error-free runs/point: 1", path.read_text())

    def test_empty_or_malformed_data_is_rejected(self):
        for saved in (
            {"rows": []}, {}, {"rows": [{}]}, {"rows": [report()], "failures": [None]},
        ):
            with self.subTest(saved=saved), self.assertRaises(ValueError):
                plot_playback.summarize(saved)

    def test_completion_assessment_does_not_change_raw_strict_flags(self):
        row = report()
        row.update(backlog_end=10, sustained=False)
        saved = {
            "rows": [row], "assessment": {"criterion": "in-window-completion"},
            "campaign_status": "partial",
        }
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / "plot.svg"
            plot_playback.plot_original(saved, path)
            ET.parse(path)
            self.assertIn("<circle ", path.read_text())
            self.assertIn("latency/backlog are observations", path.read_text())
            self.assertIn("paced (partial)", path.read_text())
        self.assertFalse(row["sustained"])

    def test_backlog_only_failure_is_not_drawn_as_a_throughput_failure(self):
        row = report()
        row.update(backlog_end=10, sustained=False)
        points, failures = plot_playback.summarize({"rows": [row]})
        self.assertEqual(points[0]["completion"], (100, 100, 100))
        self.assertEqual(points[0]["p99_ms"], (0.01, 0.01, 0.01))
        self.assertEqual(failures, [])

    def test_error_run_is_a_limit_marker_not_a_zero_throughput_point(self):
        good = report()
        bad = report()
        bad.update(error="Execution exceeded time limit", sustained=False)
        points, failures = plot_playback.summarize({"rows": [good, bad]})
        self.assertEqual(points[0]["repetitions"], 1)
        self.assertEqual(failures, [("junco", 2, "execution timeout")])

    def test_both_panels_and_preflight_refusal_are_in_the_svg(self):
        saved = {
            "rows": [report()],
            "failures": [{"engine": "tldr", "users": 768000, "reason": "KeyCap"}],
        }
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / "plot.svg"
            plot_playback.plot(saved, path)
            root = ET.parse(path).getroot()
            self.assertEqual(len(root.findall(".//{http://www.w3.org/2000/svg}polyline")), 2)
            text = path.read_text()
            for label in ("Achieved / offered", "p99", "KeyCap", "NOT zero throughput"):
                self.assertIn(label, text)


if __name__ == "__main__":
    unittest.main()
