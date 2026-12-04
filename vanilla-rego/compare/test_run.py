import json
from pathlib import Path
import tempfile
import unittest

import run


def estimate(operations=1):
    return {"operations": operations, "ns_per_iteration": 100, "confidence_interval_ns": {}}


class JoinTests(unittest.TestCase):
    def test_ratio_names_the_faster_engine(self):
        slow = estimate()
        slow["ns_per_iteration"] = 400
        for junco, rego, winner in (
            (estimate(), slow, "Junco"),
            (slow, estimate(), "Rego"),
        ):
            with self.subTest(winner=winner):
                row = run.join_results({"case": junco}, {"case": rego})[0]
                self.assertEqual(row["faster_engine"], winner)
                self.assertEqual(row["speedup"], 4)
        tied = run.join_results({"case": estimate()}, {"case": estimate()})[0]
        self.assertEqual(tied["faster_engine"], "Tie")
        self.assertEqual(tied["speedup"], 1)

    def test_inventory_uses_criterion_selected_ids(self):
        self.assertEqual(
            run.benchmark_ids("setup log\nfull_replay/case: benchmark\n\n"),
            {"full_replay/case"},
        )
        with self.assertRaisesRegex(ValueError, "no matching benchmarks"):
            run.benchmark_ids("no matches")

    def test_common_missing_case_cannot_silently_disappear(self):
        with tempfile.TemporaryDirectory() as directory:
            for engine in ("junco", "rego"):
                with self.subTest(engine=engine):
                    target = Path(directory) / engine
                    new = target / "criterion/present/new"
                    new.mkdir(parents=True)
                    (new / "estimates.json").write_text(json.dumps({
                        "slope": None,
                        "mean": {"point_estimate": 100, "confidence_interval": {}},
                    }))
                    (new / "benchmark.json").write_text(json.dumps({
                        "full_id": "present", "throughput": {"Elements": 1},
                    }))
                    with self.assertRaisesRegex(ValueError, "missing=.*absent"):
                        run.read_estimates(target, 0, {"present", "absent"})

    def test_stale_configuration_is_not_reused(self):
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / "configuration.json"
            path.write_text('{"allocator":"old"}')
            with self.assertRaisesRegex(ValueError, "stale engine configuration"):
                run.read_configuration(path, 2**63 - 1)

    def test_missing_case_is_not_silently_dropped(self):
        with self.assertRaisesRegex(ValueError, "unmatched"):
            run.join_results({"case": estimate()}, {})

    def test_different_operation_counts_cannot_be_compared(self):
        with self.assertRaisesRegex(ValueError, "operation counts"):
            run.join_results({"case": estimate(1)}, {"case": estimate(2)})

    def test_stale_measurements_are_not_reused(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            new = root / "criterion/case/new"
            new.mkdir(parents=True)
            (new / "estimates.json").write_text(json.dumps({"mean": {}}))
            with self.assertRaisesRegex(ValueError, "no fresh"):
                run.read_estimates(root, 2**63 - 1, {"case"})

    def test_nonpositive_measurements_are_errors(self):
        for value in (0, -1, float("nan"), float("inf")):
            with self.subTest(value=value):
                bad = estimate()
                bad["ns_per_iteration"] = value
                with self.assertRaisesRegex(ValueError, "nonpositive or nonfinite"):
                    run.join_results({"case": bad}, {"case": estimate()})

    def test_changed_e7_bytes_are_rejected(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            for scenario in run.SCENARIOS:
                raw = root / "raw" / scenario
                archive = root / "archive" / scenario
                raw.mkdir(parents=True)
                archive.mkdir(parents=True)
                fixture = raw / "trace.jsonl"
                fixture.write_text("original\n")
                (archive / "fixture.sha256").write_text(
                    f"{run.digest(fixture)}  trace.jsonl\n"
                )
            run.verify_e7(root / "raw", root / "archive")
            (root / "raw/append1/trace.jsonl").write_text("changed\n")
            with self.assertRaisesRegex(ValueError, "differs from recorded bytes"):
                run.verify_e7(root / "raw", root / "archive")


if __name__ == "__main__":
    unittest.main()
