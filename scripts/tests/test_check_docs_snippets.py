"""Check how expected-error fences interpret Lean's diagnostic output."""

import json
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest
from unittest import mock


SCRIPTS = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(SCRIPTS))
import check_docs_snippets as checker


class ExpectedErrorTests(unittest.TestCase):
    def test_only_an_error_can_match_the_expected_diagnostic(self) -> None:
        snippet = checker.Snippet(
            source=checker.ROOT / "README.md",
            line=1,
            ordinal=1,
            body="import Init\n#check exampleName\n",
            expect_error=True,
            expected_diagnostic="Counter-example FOUND",
        )
        unrelated = {"severity": "error", "data": "unknown identifier"}
        cases = [
            ("information", 1, [
                {"severity": "information", "data": "Counter-example FOUND"},
                unrelated,
            ], False),
            ("warning", 1, [
                {"severity": "warning", "data": "Counter-example FOUND"},
                unrelated,
            ], False),
            ("expected error", 1, [
                {"severity": "error", "data": "Counter-example FOUND\nWitness: 2"},
            ], True),
            ("successful exit", 0, [], False),
            ("non-diagnostic output", 1, ["Counter-example FOUND"], False),
        ]
        with tempfile.TemporaryDirectory() as tmp:
            for label, status, messages, expected in cases:
                with self.subTest(label=label):
                    output = "\n".join(
                        json.dumps(message) if isinstance(message, dict) else message
                        for message in messages
                    )
                    result = subprocess.CompletedProcess([], status, stdout=output)
                    with mock.patch.object(checker.subprocess, "run", return_value=result):
                        _, passed, _ = checker.compile_expected_error((snippet, Path(tmp), 10))
                    self.assertEqual(passed, expected)


if __name__ == "__main__":
    unittest.main()
