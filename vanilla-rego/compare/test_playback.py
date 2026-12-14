import copy
from pathlib import Path
import tempfile
import unittest
from unittest import mock
import xml.etree.ElementTree as ET

import playback


def report():
    config = {
        "users": 2, "group_size": 17, "per_user_millihz": 1000, "warmup_ms": 500,
        "measurement_ms": 1000, "drain_ms": 100, "max_p99_ms": 100,
        "min_completion_ratio": 0.99, "capacity": False,
    }
    latency = {"count": 2, "mean_us": 10, "p50_us": 10, "p95_us": 10,
               "p99_us": 10, "max_us": 10}
    return {
        "workload": playback.WORKLOAD, "config": config,
        "input_mode": playback.INPUT_MODE,
        "engine": "junco", "offered": 2, "offered_per_second": 2,
        "completed_in_window": 2, "completed_including_drain": 2,
        "processed": 3,
        "achieved_per_second": 2, "allowed": 1, "denied": 1,
        "latency": latency, "service": latency.copy(), "sustained": True,
        "backlog_start": 0, "backlog_end": 0, "error": None,
    }


class PlaybackTests(unittest.TestCase):
    def test_memory_cap_wraps_only_engine_and_detects_oom_kill(self):
        plain = playback.engine_command("junco", ["c.json"], 2)
        self.assertEqual(plain[:3], ["taskset", "--cpu-list", "2"])
        with tempfile.TemporaryDirectory() as directory:
            events = Path(directory) / "memory.events"
            capped = playback.engine_command("junco", ["c.json"], 2, "2G", events)
            self.assertEqual(capped[:4], ["systemd-run", "--user", "--scope", "--quiet"])
            self.assertIn("MemoryMax=2G", capped)
            self.assertIn("MemorySwapMax=0", capped)
            self.assertEqual(capped[-len(plain):], plain)
            self.assertFalse(playback.oom_killed(events))
            events.write_text("low 0\nhigh 0\nmax 3\noom 1\noom_kill 0\n")
            self.assertFalse(playback.oom_killed(events))
            events.write_text("low 0\nhigh 0\nmax 9\noom 1\noom_kill 1\n")
            self.assertTrue(playback.oom_killed(events))

    def test_paced_measurement_cannot_start_if_full_replay_engines_disagree(self):
        commands = []

        def execute(command, **_kwargs):
            commands.append(command)
            if command[0] == "cargo":
                return
            self.assertIn("--verify", command, "timed process launched before the full replay gate")
            _, _, config_path, output_path, count = command
            config = playback.json.loads(Path(config_path).read_text())
            events = int(count)
            digest = "2" if "/tldr/" in command[0] else "1"
            Path(output_path).write_text(playback.json.dumps({
                "workload": playback.WORKLOAD, "config": config,
                "input_mode": playback.INPUT_MODE,
                "junco_rev": "junco-pin", "regorus_rev": "rego-pin",
                "events": events, "allowed": events, "denied": 0,
                "dataset_sha256": digest * 64, "outcome_sha256": "3" * 64,
                "reference_outcome_sha256": "3" * 64, "accepted_history_sha256": "4" * 64,
            }))

        with tempfile.TemporaryDirectory() as directory:
            arguments = [
                "playback.py", "--users", "3", "--warmup", "0", "--seconds", "0.1",
                "--engines", "junco", "rego", "tldr",
                "--repeats", "1", "--output", str(Path(directory) / "output"),
            ]
            with (
                mock.patch("sys.argv", arguments),
                mock.patch.object(playback, "fingerprints", return_value={}),
                mock.patch.object(playback, "provenance", return_value={}),
                mock.patch.object(playback.platform, "platform", return_value="test"),
                mock.patch.object(playback.subprocess, "run", side_effect=execute),
                self.assertRaisesRegex(ValueError, "dataset_sha256"),
            ):
                playback.main()
        self.assertEqual(len(commands), 6)

    def test_full_replay_rejects_truncation_or_reference_disagreement(self):
        config = report()["config"]
        good = {
            "workload": playback.WORKLOAD, "config": config,
            "input_mode": playback.INPUT_MODE,
            "junco_rev": "junco-pin", "regorus_rev": "rego-pin",
            "events": 3, "allowed": 2, "denied": 1,
            "dataset_sha256": "1" * 64, "outcome_sha256": "2" * 64,
            "reference_outcome_sha256": "2" * 64, "accepted_history_sha256": "3" * 64,
        }
        playback.validate_conformance(good, config, 3)
        playback.match_conformance(good, copy.deepcopy(good))
        for field, value in (
            ("events", 2), ("allowed", 1), ("reference_outcome_sha256", "4" * 64),
            ("input_mode", "constructed-in-timing"),
        ):
            changed = copy.deepcopy(good)
            changed[field] = value
            with self.subTest(field=field), self.assertRaises(ValueError):
                playback.validate_conformance(changed, config, 3)
        for field in ("dataset_sha256", "outcome_sha256", "accepted_history_sha256"):
            changed = copy.deepcopy(good)
            changed[field] = "4" * 64
            with self.subTest(field=field), self.assertRaisesRegex(ValueError, field):
                playback.match_conformance(good, changed)

    def test_isolated_engine_still_must_pass_full_reference_replay(self):
        commands = []

        def execute(command, **_kwargs):
            commands.append(command)
            if command[0] == "cargo":
                return
            self.assertIn("--verify", command, "timing started without reference agreement")
            _, _, config_path, output_path, count = command
            events = int(count)
            Path(output_path).write_text(playback.json.dumps({
                "workload": playback.WORKLOAD,
                "input_mode": playback.INPUT_MODE,
                "config": playback.json.loads(Path(config_path).read_text()),
                "events": events, "allowed": events, "denied": 0,
                "dataset_sha256": "1" * 64, "outcome_sha256": "2" * 64,
                "reference_outcome_sha256": "3" * 64, "accepted_history_sha256": "4" * 64,
            }))

        with tempfile.TemporaryDirectory() as directory:
            with (
                mock.patch("sys.argv", [
                    "playback.py", "--engines", "tldr", "--users", "3",
                    "--warmup", "0", "--seconds", "0.1", "--repeats", "1",
                    "--output", str(Path(directory) / "output"),
                ]),
                mock.patch.object(playback, "fingerprints", return_value={}),
                mock.patch.object(playback, "provenance", return_value={}),
                mock.patch.object(playback.platform, "platform", return_value="test"),
                mock.patch.object(playback.subprocess, "run", side_effect=execute),
                self.assertRaisesRegex(ValueError, "independent reference"),
            ):
                playback.main()
        self.assertEqual(len(commands), 2)

    def test_schedule_count_handles_staggered_warmup_and_fractional_rate(self):
        config = report()["config"]
        config.update(users=3, per_user_millihz=930, warmup_ms=1000, measurement_ms=2000)
        self.assertEqual(playback.offered_calls(config), 6)
        config.update(users=1, per_user_millihz=1000, warmup_ms=0, measurement_ms=1000)
        self.assertEqual(playback.offered_calls(config), 1)

    def test_mismatched_workload_counts_and_nan_latencies_are_rejected(self):
        original = report()
        playback.validate_report(original, original["config"])
        for field, value in (
            ("workload", "other"), ("offered", 3), ("allowed", 0),
            ("input_mode", "constructed-in-timing"),
        ):
            changed = copy.deepcopy(original)
            changed[field] = value
            with self.subTest(field=field), self.assertRaises(ValueError):
                playback.validate_report(changed, original["config"])
        changed = copy.deepcopy(original)
        changed["latency"]["p99_us"] = float("nan")
        with self.assertRaisesRegex(ValueError, "latency"):
            playback.validate_report(changed, original["config"])

    def test_drained_calls_cannot_inflate_achieved_throughput(self):
        row = report()
        row.update(completed_in_window=1, achieved_per_second=1, backlog_end=1, sustained=False)
        playback.validate_report(row, row["config"])
        row["achieved_per_second"] = 2
        with self.assertRaisesRegex(ValueError, "outside"):
            playback.validate_report(row, row["config"])

    def test_backlog_growth_fails_even_with_matching_throughput(self):
        row = report()
        row["backlog_end"] = 10
        with self.assertRaisesRegex(ValueError, "sustainability"):
            playback.validate_report(row, row["config"])
        row["sustained"] = False
        playback.validate_report(row, row["config"])

    def test_errors_are_excluded_from_medians_and_mark_steps_failed(self):
        good = report()
        bad = copy.deepcopy(good)
        bad.update(error="evaluation limit", sustained=False, achieved_per_second=1000)
        summary = playback.summarize([good, bad])
        self.assertEqual(summary[0]["median_achieved_per_second"], 2)
        self.assertEqual(summary[0]["valid_repetitions"], 1)
        self.assertFalse(summary[0]["all_sustained"])
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / "plot.svg"
            playback.plot(summary, "paced", path)
            ET.parse(path)
            self.assertIn("failed step", path.read_text())

    def test_capacity_cannot_be_reported_as_sustainable_paced_load(self):
        row = report()
        row["config"]["capacity"] = True
        with self.assertRaisesRegex(ValueError, "unpaced"):
            playback.validate_report(row, row["config"])
        row.update(sustained=None, offered_per_second=None)
        playback.validate_report(row, row["config"])

    def test_all_engine_plot_keeps_all_curves_and_labels(self):
        rows = [dict(report(), engine=engine) for engine in playback.ENGINES]
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / "plot.svg"
            playback.plot(playback.summarize(rows), "paced", path)
            root = ET.parse(path).getroot()
            polylines = root.findall(".//{http://www.w3.org/2000/svg}polyline")
            self.assertEqual(len(polylines), len(playback.ENGINES) + 1)
            for label, color in playback.STYLES.values():
                self.assertIn(label, path.read_text())
                self.assertTrue(any(line.attrib["stroke"] == color for line in polylines))


if __name__ == "__main__":
    unittest.main()
