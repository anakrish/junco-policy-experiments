# Copyright (c) Microsoft Corporation.
# Licensed under the MIT License.
import contextlib
import io
import unittest

import e7_join


class JoinTests(unittest.TestCase):
    def row(self, side, rep=1, verdict="allow", sample=0):
        return (rep, "default" if side == "j" else "B", 0, "candidate", verdict, "0", sample)

    def check_join(self, jrows, urows, expected=None):
        with contextlib.redirect_stdout(io.StringIO()):
            return e7_join.join(jrows, urows, pairs=[("default", "B")], expected=expected)

    def test_refusal_is_distinct_from_an_opposite_verdict(self):
        self.assertEqual(self.check_join([self.row("j", verdict="uncert")], [self.row("u")]), 0)
        self.assertNotEqual(self.check_join([self.row("j", verdict="deny")], [self.row("u")]), 0)

    def test_missing_repetition_cannot_hide_behind_collapsed_answers(self):
        self.assertNotEqual(self.check_join(
            [self.row("j"), self.row("j", rep=2)], [self.row("u")]), 0)

    def test_missing_asks_on_both_sides_fail_fixture_validation(self):
        expected = {(None, (0, "candidate", 0)): "allow",
                    (None, (0, "missing", 0)): "allow"}
        self.assertNotEqual(self.check_join([self.row("j")], [self.row("u")], expected), 0)

    def test_repeated_snapshot_samples_remain_separate(self):
        jrows = [self.row("j", sample=i) for i in range(8)]
        urows = [self.row("u", sample=i) for i in range(8)]
        self.assertEqual(len(e7_join.collapse(jrows)[0]), 8)
        self.assertEqual(self.check_join(jrows, urows), 0)
        self.assertNotEqual(self.check_join(jrows + jrows[:1], urows), 0)

    def test_unstable_and_engine_error_results_fail(self):
        jrows = [self.row("j"), self.row("j", rep=2, verdict="deny")]
        urows = [self.row("u"), self.row("u", rep=2)]
        self.assertNotEqual(self.check_join(jrows, urows), 0)
        self.assertNotEqual(self.check_join([self.row("j")], [self.row("u", verdict="error")]), 0)

    def test_equal_but_incorrect_answers_fail_the_independent_reference(self):
        expected = {(None, (0, "candidate", 0)): "deny"}
        self.assertNotEqual(self.check_join([self.row("j")], [self.row("u")], expected), 0)

    def test_entirely_missing_repetitions_fail(self):
        with contextlib.redirect_stdout(io.StringIO()):
            result = e7_join.join([self.row("j")], [self.row("u")],
                                  pairs=[("default", "B")], expected_reps=2)
        self.assertNotEqual(result, 0)


if __name__ == "__main__":
    unittest.main()
