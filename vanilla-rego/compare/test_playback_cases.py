import copy
import json
from pathlib import Path
import subprocess
import tempfile
import unittest
from unittest import mock
import xml.etree.ElementTree as ET

import playback
import playback_cases
from test_playback import report


def saved_result():
    row = report()
    row.update(
        repeat=1, conformance_id="paced-2", junco_rev="junco-pin", regorus_rev="rvm-pin",
        cpu_affinity="2",
    )
    config = row["config"]
    events = playback.arrivals_before(config, config["warmup_ms"] + config["measurement_ms"])
    verified = {
        "workload": playback.WORKLOAD, "input_mode": playback.INPUT_MODE,
        "junco_rev": row["junco_rev"], "regorus_rev": row["regorus_rev"],
        "config": config, "events": events, "allowed": events, "denied": 0,
        "dataset_sha256": "1" * 64, "outcome_sha256": "2" * 64,
        "reference_outcome_sha256": "2" * 64, "accepted_history_sha256": "3" * 64,
    }
    return {
        "rows": [row], "source_sha256": {name: "4" * 64 for name in playback.SOURCES},
        "host": {"requested_cpu": 2},
        "conformance": {"paced-2": {
            "scope": "complete-offered-dataset", "reports": {"junco": verified},
        }},
    }


class PlaybackCasesTests(unittest.TestCase):
    def test_reuse_accepts_recorded_proc_status_affinity(self):
        saved = saved_result()
        combined = {
            "source_sha256": saved["source_sha256"], "rows": [], "conformance": {},
            "methodology": {"cpu": 2},
        }
        case = {"id": "junco-2", "engine": "junco"}
        playback_cases.append_result(combined, saved, case, saved["rows"][0]["config"])
        self.assertEqual(case["result"], "PASS")

    def test_reuse_checks_requested_and_actual_cpu_even_for_the_first_case(self):
        for field in ("requested", "actual"):
            saved = saved_result()
            combined = {
                "source_sha256": saved["source_sha256"], "rows": [], "conformance": {},
                "methodology": {"cpu": 2},
            }
            if field == "requested":
                saved["host"]["requested_cpu"] = 3
            else:
                saved["rows"][0]["cpu_affinity"] = "3"
            with self.subTest(field=field), self.assertRaisesRegex(ValueError, "CPU"):
                playback_cases.append_result(
                    combined, saved, {"id": "junco-2", "engine": "junco"}, saved["rows"][0]["config"],
                )
            self.assertEqual(combined["rows"], [])

    def test_reuse_selects_first_recorded_repetition_not_best(self):
        saved = saved_result()
        good = copy.deepcopy(saved["rows"][0])
        good["repeat"] = 2
        saved["rows"][0].update(error="engine error", sustained=False)
        saved["rows"].append(good)
        combined = {"source_sha256": saved["source_sha256"], "rows": [], "conformance": {}}
        case = {"id": "junco-2", "engine": "junco"}
        playback_cases.append_result(combined, saved, case, good["config"])
        self.assertEqual(case["result"], "ERROR")
        self.assertEqual(case["selected_repetition"], 1)
        self.assertEqual(combined["rows"][0]["conformance_id"], "junco-2")
        self.assertFalse(combined["rows"][0]["sustained"])

    def test_reuse_rejects_changed_sources_or_incomplete_proofs(self):
        for field in ("sources", "events", "revision", "host"):
            saved = saved_result()
            combined = {
                "source_sha256": saved["source_sha256"].copy(), "rows": [], "conformance": {},
            }
            if field == "sources":
                saved["source_sha256"]["playback.py"] = "different"
            elif field == "events":
                saved["conformance"]["paced-2"]["reports"]["junco"]["events"] -= 1
            elif field == "revision":
                saved["rows"][0]["junco_rev"] = "different"
            else:
                combined["host"] = {"requested_cpu": 3}
            with self.subTest(field=field), self.assertRaises(ValueError):
                playback_cases.append_result(
                    combined, saved, {"id": "junco-2", "engine": "junco"}, saved["rows"][0]["config"],
                )
            self.assertEqual(combined["rows"], [])

    def test_verification_failures_continue_without_fabricated_measurements(self):
        commands = []

        def execute(command, stdout, **_kwargs):
            commands.append(command)
            stdout.write("KeyCap\n" if len(commands) == 1 else "Execution exceeded time limit\n")
            return subprocess.CompletedProcess(command, 1)

        with tempfile.TemporaryDirectory() as directory:
            output = Path(directory) / "results"
            with (
                mock.patch("sys.argv", [
                    "playback_cases.py", "--cases", "tldr:2", "rego:3", "--output", str(output),
                ]),
                mock.patch.object(playback, "fingerprints", return_value={}),
                mock.patch.object(playback, "provenance", return_value={}),
                mock.patch.object(playback_cases.subprocess, "run", side_effect=execute),
            ):
                self.assertEqual(playback_cases.main(), 1)
            saved = json.loads((output / "comparison.json").read_text())
            self.assertEqual(len(commands), 2)
            self.assertEqual(saved["campaign_status"], "completed_with_errors")
            self.assertEqual(saved["rows"], [])
            self.assertEqual([case["result"] for case in saved["cases"]], ["ERROR", "ERROR"])
            self.assertEqual([item["reason"] for item in saved["failures"]], ["KeyCap", "RVM execution timer"])
            for name in ("throughput.svg", "capacity-and-latency.svg"):
                ET.parse(output / name)


if __name__ == "__main__":
    unittest.main()
