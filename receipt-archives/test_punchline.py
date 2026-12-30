"""Offline checks for the replay verdicts. Run python -B test_punchline.py."""
import hashlib
import json
import os
import shutil
import tempfile
from pathlib import Path
from subprocess import CompletedProcess
import unittest

import replay_p_vs_np as r


FILE = "BareRH.lean"
POS = {"line": 3, "column": 20}
MESSAGE = """Type mismatch
  iUsedLeanToProveRH
has type
  RiemannHypothesis = RiemannHypothesis
but is expected to have type
  RiemannHypothesis"""
JUDGMENTS = json.loads(
    Path(__file__).with_name("2026-11-24-p-vs-np-replay.json").read_text(encoding="utf-8")
)["export_judgments"]


def diagnostic(**changes):
    row = dict(fileName=FILE, pos=POS, severity="error", isSilent=False, data=MESSAGE)
    row.update(changes)
    return json.dumps(row) + "\n"


def lean(stdout, rc=1, stderr=""):
    return r.classify_lean(CompletedProcess(["lean"], rc, stdout, stderr), FILE, POS, MESSAGE)


def judge(label, rc, stdout="", stderr=""):
    return r.classify_judge(CompletedProcess(["lake", "comparator"], rc, stdout, stderr), label)


class PunchlineTests(unittest.TestCase):
    def test_lean_outcomes(self):
        self.assertEqual(lean(diagnostic()), "expected_rejection")
        self.assertEqual(lean("", rc=0), "unexpected_acceptance")
        self.assertEqual(lean(diagnostic(), rc=2), "wrong_failure")
        self.assertEqual(lean(diagnostic(), stderr="other error\n"), "wrong_failure")

    def test_lean_requires_the_specific_error(self):
        for change in (
            dict(fileName="Other.lean"), dict(pos=dict(POS, column=21)),
            dict(pos=dict(POS, line=4)), dict(severity="warning"), dict(isSilent=True),
            dict(data="Unknown identifier `iUsedLeanToProveRH`"),
            dict(data=MESSAGE.replace("iUsedLeanToProveRH", "other")),
            dict(data=MESSAGE.replace(" = RiemannHypothesis", " = False")),
            dict(data=MESSAGE.rsplit("\n", 1)[0] + "\n  True"),
        ):
            with self.subTest(change=change):
                self.assertEqual(lean(diagnostic(**change)), "wrong_failure")

    def test_lean_rejects_incidental_matches(self):
        for output in ("", "not JSON\n", "{}\n", diagnostic() * 2,
                       diagnostic() + diagnostic(data="Unknown identifier"),
                       diagnostic() + "trailing failure\n"):
            with self.subTest(output=output):
                self.assertEqual(lean(output), "wrong_failure")

    def test_archived_judgments(self):
        for label, receipt in JUDGMENTS.items():
            text = "\n".join(receipt["output"]) + "\n"
            expected = "accepted" if label == "AsWritten" else "expected_rejection"
            for streams in ((text, ""), ("", text)):
                with self.subTest(label=label, stderr=bool(streams[1])):
                    self.assertEqual(judge(label, receipt["exit"], *streams), expected)

    def test_judge_is_bound_to_the_challenge(self):
        accepted = "\n".join(JUDGMENTS["AsWritten"]["output"]) + "\n"
        yes = JUDGMENTS["BareYes"]["output"][0] + "\n"
        self.assertEqual(judge("AsWritten", 1, yes), "wrong_failure")
        self.assertEqual(judge("AsWritten", 0, "Your solution is okay!"), "wrong_failure")
        self.assertEqual(judge("BareNo", 1, yes), "wrong_failure")
        self.assertEqual(judge("BareYes", 2, yes), "wrong_failure")
        self.assertEqual(judge("BareYes", 1, yes, "extra error\n"), "wrong_failure")
        self.assertEqual(judge("BareYes", 1, yes * 2), "wrong_failure")
        for label in ("BareYes", "BareNo"):
            self.assertEqual(judge(label, 0, accepted), "unexpected_acceptance")


@unittest.skipUnless(shutil.which("lean"), "put Lean 4.33.1 on PATH to exercise compilation")
class ReceiptTests(unittest.TestCase):
    # Plain Lean, no Mathlib or network. Only the supplied proof changes.
    prefix = "namespace Hearthline.Punchline\ntheorem ticket : True = True := rfl\n"
    case = ("Toy", "True", "ticket", "True = True")

    def exercise(self, root, term):
        with r.receipt_directory(root) as work:
            env = dict(os.environ, LEAN_PATH=str(work))
            r.check_bare(shutil.which("lean"), work, env, self.prefix,
                         "example : True := " + term, self.case)

    def test_dispatch_and_preservation(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            self.exercise(root, "ticket")
            with self.assertRaisesRegex(RuntimeError, "wrong_failure"):
                self.exercise(root, "misspelled")
            with self.assertRaises(r.UnexpectedAcceptance):
                self.exercise(root, "True.intro")
            self.assertEqual(len(list(root.iterdir())), 3)
            for work in root.iterdir():
                report = json.loads((work / "run.json").read_text(encoding="utf-8"))
                logs = (work / "commands.jsonl").read_text(encoding="utf-8").splitlines()
                outcome = json.loads(logs[0])["outcome"]
                if outcome == "unexpected_acceptance":
                    self.assertEqual(report["status"], outcome)
                    for name in ("Toy.lean", "Toy.olean", "commands.jsonl"):
                        self.assertEqual(report["sha256"][name],
                                         hashlib.sha256((work / name).read_bytes()).hexdigest())
                    self.assertIn("does not depend on any axioms", json.loads(logs[1])["stdout"])
                elif outcome == "wrong_failure":
                    self.assertEqual(report["status"], "stopped")
                    self.assertIn("misspelled", json.loads(logs[0])["stdout"])
                else:
                    self.assertEqual(outcome, "expected_rejection")
                    self.assertEqual(report["status"], "passed")


if __name__ == "__main__":
    unittest.main()
