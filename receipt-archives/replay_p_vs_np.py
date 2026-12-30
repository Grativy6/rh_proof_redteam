"""Replay the RH and P/NP jokes and require four specific Lean rejections."""
import argparse
from contextlib import contextmanager
from datetime import datetime, timezone
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
from urllib.request import urlopen

ROOT = Path(__file__).resolve().parent
PIN = "86a2f58a4d7a3a0637d15d5b2ce627592b54b956"
UPSTREAM = {
    "FormalConjecturesForMathlib.Computability.BitstringEncoding":
        "2f9fb7cb92e9b7a0fd4f16cec9f7b911d08ae28c155440b980546d10a13b8764",
    "FormalConjecturesForMathlib.Computability.Complexity":
        "aca88dff2908a54d4995ce5a7e65066fca64fb291d834b349c630903ae325bd5",
}
PROBE = """
import Lean
import PvsNPDoubleFeature
open Lean Elab Command in
run_cmd do
  if (← getEnv).contains `ComplexityTheory.P_ne_NP then
    throwError "Imported the upstream open-conjecture declaration"
  for n in [`Hearthline.Punchline.iUsedLeanToProveRH,
            `Hearthline.Punchline.iProvedPEqualsNP, `Hearthline.Punchline.iProvedPNotEqualsNP,
            `Hearthline.Punchline.atLeastOneHeadline, `Hearthline.Punchline.noDoublePrize] do
    let axs ← collectAxioms n
    for a in axs do
      unless #["propext", "Classical.choice", "Quot.sound"].contains a.toString do
        throwError "Unexpected axiom {a} in {n}"
"""


def classify_lean(run, filename, position, message):
    """A single error at the offered term must account for the entire failure."""
    if run.returncode == 0:
        return "unexpected_acceptance"
    if run.returncode == 1 and not run.stderr.strip():
        try:
            diag = json.loads(run.stdout)  # also rejects a second JSON diagnostic
        except ValueError:
            return "wrong_failure"
        expected = {"severity": "error", "isSilent": False, "fileName": filename,
                    "pos": position, "data": message}
        if isinstance(diag, dict) and all(diag.get(k) == v for k, v in expected.items()):
            return "expected_rejection"
    return "wrong_failure"


def classify_judge(run, label):
    lines = (run.stdout + "\n" + run.stderr).strip().splitlines()
    if label == "AsWritten":
        if run.returncode == 0 and lines == [
            "Running nanoda kernel on solution", "nanoda kernel accepts the solution",
            "Running Lean default kernel on solution", "Lean default kernel accepts the solution",
            "Your solution is okay!",
        ]:
            return "accepted"
        return "wrong_failure"
    if run.returncode == 0:
        return "unexpected_acceptance"
    name = {"BareYes": "iProvedPEqualsNP", "BareNo": "iProvedPNotEqualsNP"}[label]
    expected = f"error: Challenge and solution theorem statement do not match: 'Hearthline.Punchline.{name}'"
    if run.returncode == 1 and lines == [expected]:
        return "expected_rejection"
    return "wrong_failure"


def write_json(path, data):
    path.write_text(json.dumps(data, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")


class UnexpectedAcceptance(RuntimeError):
    """A negative control compiled or passed comparison. Keep the run for review."""


@contextmanager
def receipt_directory(root):
    root = root.resolve()
    root.mkdir(parents=True, exist_ok=True)
    start = datetime.now(timezone.utc)
    work = Path(tempfile.mkdtemp(prefix=start.strftime("%Y%m%dT%H%M%SZ-"), dir=root))
    print(f"Receipts: {work}", flush=True)
    report = {"started_utc": start.isoformat(), "status": "running", "formal_conjectures": PIN}
    write_json(work / "run.json", report)
    try:
        shutil.copyfile(__file__, work / "replay_p_vs_np.py")
        yield work
        report["status"] = "passed"
    except BaseException as exc:
        status = "unexpected_acceptance" if isinstance(exc, UnexpectedAcceptance) else "stopped"
        report.update(status=status, reason=str(exc))
        raise
    finally:
        report["finished_utc"] = datetime.now(timezone.utc).isoformat()
        report["sha256"] = {
            p.relative_to(work).as_posix(): hashlib.sha256(p.read_bytes()).hexdigest()
            for p in sorted(work.rglob("*")) if p.is_file() and p != work / "run.json"
        }
        write_json(work / "run.json", report)


def call(args, work, env, *, label=None, classify=None, expected=None):
    """Persist the verdict and both output streams before enforcing the result."""
    run = subprocess.run(args, cwd=work, env=env, capture_output=True,
                         encoding="utf-8", errors="replace")
    outcome = classify(run) if classify else ("accepted" if run.returncode == 0 else "wrong_failure")
    record = {"command": list(map(str, args)), "exit": run.returncode, "outcome": outcome,
              "stdout": run.stdout, "stderr": run.stderr}
    if label:
        record.update(label=label, expected=expected)
    with (work / "commands.jsonl").open("a", encoding="utf-8") as out:
        out.write(json.dumps(record, ensure_ascii=False) + "\n")
    if label:
        print(f"{label}: {outcome}", flush=True)
    if outcome == "unexpected_acceptance":
        raise UnexpectedAcceptance(f"{label}: UNEXPECTED ACCEPTANCE. Review the saved statement and axioms.")
    if outcome == "wrong_failure":
        raise RuntimeError(f"{label or args}: wrong_failure (exit {run.returncode})\n"
                           f"{run.stdout}\n{run.stderr}")
    return run.stdout


# Run one raw submission at a time, before #guard_msgs can mask an acceptance.
# Each row names the saved module, target, offered term and its actual type.
CONTROLS = {
    "IUsedLeanToProveRH": [
        ("BareRH", "RiemannHypothesis", "iUsedLeanToProveRH", "RiemannHypothesis = RiemannHypothesis"),
    ],
    "PvsNPDoubleFeature": [
        ("BareYes", "P = NP", "iProvedPEqualsNP", "(P = NP) = (P = NP)"),
        ("BareNo", "P ≠ NP", "iProvedPNotEqualsNP", "(P ≠ NP) = (P ≠ NP)"),
        ("BareBoth", "P = NP ∧ P ≠ NP", "both", "(P = NP) = (P = NP) ∧ (P ≠ NP) = (P ≠ NP)"),
    ],
}


def check_bare(lean, work, env, prefix, example, case):
    label, target, term, actual = case
    # A named declaration leaves an inspectable .olean if Lean accepts it.
    if not example.startswith(f"example : {target} :="):
        raise ValueError(f"{label}: missing or changed control for {target}")
    declaration = example.replace("example", "theorem submitted" + label, 1)
    source = prefix + declaration + "\n\nend Hearthline.Punchline\n"
    filename = label + ".lean"
    (work / filename).write_text(source, encoding="utf-8")
    lines = (prefix + declaration).splitlines()
    pos = {"line": len(lines), "column": len(lines[-1]) - len(term)}
    msg = f"Type mismatch\n  {term}\nhas type\n  {actual}\nbut is expected to have type\n  {target}"
    try:
        call([lean, "-j", "2", "--json", "-o", label + ".olean", filename], work, env,
             label=label, expected={"data": msg, "pos": pos, "fileName": filename},
             classify=lambda run: classify_lean(run, filename, pos, msg))
    except UnexpectedAcceptance:
        # Inspect the actual compiled declaration. A failed inspection must never
        # overwrite the original verdict (e.g. if no object file was produced).
        audit = "Inspect" + label + ".lean"
        name = "Hearthline.Punchline.submitted" + label
        try:
            (work / audit).write_text(f"import {label}\n#print {name}\n#print axioms {name}\n",
                                      encoding="utf-8")
            call([lean, audit], work, env)
        except (OSError, RuntimeError) as exc:
            print(f"Inspection failed: {exc}", file=sys.stderr)
        raise


def check_controls(lean, work, env, module):
    source = (work / (module + ".lean")).read_text(encoding="utf-8")
    prefix, controls = source.split("-- Bare controls.", 1)
    blocks = controls.split("\n#guard_msgs in\n")[1:]
    if len(blocks) != len(CONTROLS[module]):
        raise ValueError(f"{module}: unexpected number of guarded controls")
    for block, case in zip(blocks, CONTROLS[module]):
        check_bare(lean, work, env, prefix, block.split("\n\n", 1)[0], case)


EXPORT_PIN = "15f6055e299ad5b89345e533cc2192f4cc00f659"
EXPORT_FILES = {"Export.lean": "1c60d571dc24bfb99e7cbb218d8d489919bbc871238f6db9c76248521fbea998",
                "Main.lean": "bd8e350903f1382b25fe767f9086dd9882000f01085f7046ea06545e7848842a"}
AXIOMS = ["propext", "Quot.sound", "Classical.choice"]
# Lean 4.36's comparator-from-export test names these primitives for comparison in both exports.
PRIMITIVES = """propext Quot.sound Classical.choice Quot Quot.mk Quot.lift Quot.ind
Nat.add Nat.sub Nat.mul Nat.pow Nat.gcd Nat.div Nat.mod Nat.beq Nat.ble Nat.land Nat.lor
Nat.xor Nat.shiftLeft Nat.shiftRight String.ofList Char.ofNat List eagerReduce Nat String
String.mk Char optParam autoParam semiOutParam outParam""".split()
WRITTEN = [
    ("iProvedPEqualsNP", "(P = NP) = (P = NP)", "rfl"),
    ("iProvedPNotEqualsNP", "(P ≠ NP) = (P ≠ NP)", "rfl"),
    ("atLeastOneHeadline", "P = NP ∨ P ≠ NP", "Classical.em _"),
    ("noDoublePrize", "¬ (P = NP ∧ P ≠ NP)", "fun h => h.2 h.1"),
]


def pinned_bytes(repository, revision, path, expected):
    with urlopen(f"https://raw.githubusercontent.com/{repository}/{revision}/{path}", timeout=25) as stream:
        data = stream.read()
    if hashlib.sha256(data).hexdigest() != expected:
        raise ValueError(f"Source hash mismatch for {repository}/{path}")
    return data


def write_exports(lean, work, env, destination):
    destination = destination.resolve()
    destination.mkdir(parents=True, exist_ok=True)
    exporter = work / "exporter"
    exporter.mkdir(exist_ok=True)
    for name, digest in EXPORT_FILES.items():
        (exporter / name).write_bytes(pinned_bytes("leanprover/lean4export", EXPORT_PIN, name, digest))
    env = dict(env, LEAN_PATH=str(exporter) + os.pathsep + env["LEAN_PATH"])
    call([lean, "-j", "2", "-o", "Export.olean", "Export.lean"], exporter, env)

    def export(module, names, output):
        args = [lean, "-j", "2", "--run", "Main.lean", module, "--", *names, *PRIMITIVES]
        # Keep a partial file if the exporter stops. Complete exports need only one copy here.
        temp_output = work / (module + ".ndjson")
        with temp_output.open("wb") as out:
            subprocess.run(args, cwd=exporter, env=env, stdout=out, check=True)
        temp_output.replace(output)

    def qualified(items):
        return ["Hearthline.Punchline." + entry[0] for entry in items]

    export("PvsNPDoubleFeature", qualified(WRITTEN), destination / "double-feature.ndjson")
    # Placeholder bodies here specify the two independent challenge statements. They are never
    # imported by the submitted solution, whose separate export allows only AXIOMS above.
    challenges = {"AsWritten": WRITTEN, "BareYes": [(WRITTEN[0][0], "P = NP", "by sorry")],
                  "BareNo": [(WRITTEN[1][0], "P ≠ NP", "by sorry")]}
    for label, items in challenges.items():
        module = "Challenge" + label
        challenge = ("import FormalConjecturesForMathlib.Computability.Complexity\n"
                     "namespace Hearthline.Punchline\nopen ComplexityTheory\n"
                     + "".join(f"theorem {name} : {ty} := {body}\n" for name, ty, body in items)
                     + "end Hearthline.Punchline\n")
        (work / (module + ".lean")).write_text(challenge, encoding="utf-8")
        call([lean, "-j", "2", "-o", module + ".olean", module + ".lean"], work, env)
        export(module, qualified(items), destination / (module + ".ndjson"))
        (destination / (module + ".lean")).write_text(challenge, encoding="utf-8")
        config = {"challenge_module": module, "solution_module": "PvsNPDoubleFeature",
                  "theorem_names": qualified(items), "permitted_axioms": AXIOMS,
                  "external_kernels": {"nanoda": ["nanoda_bin"]}}
        (destination / (label + ".json")).write_text(json.dumps(config, indent=2) + "\n", encoding="utf-8")
    print("Wrote the four exports and three comparison challenges.", flush=True)


def judge_exports(folder, binaries):
    folder, binaries = folder.resolve(), binaries.resolve()
    env = dict(os.environ, PATH=str(binaries) + os.pathsep + os.environ.get("PATH", ""),
               LEAN_SYSROOT=str(binaries.parent))
    # Record both rejection controls even on hosts that cannot launch the positive kernels.
    for label in ("BareYes", "BareNo", "AsWritten"):
        args = [binaries / "lake", "comparator", "--config", label + ".json",
                "--challenge-from-export", "Challenge" + label + ".ndjson",
                "--solution-from-export", "double-feature.ndjson"]
        call(args, folder, env, label="comparator/" + label,
             expected="accepted" if label == "AsWritten" else "statement mismatch for " + label,
             classify=lambda run: classify_judge(run, label))


def main():
    sys.stdout.reconfigure(encoding="utf-8")
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--lean-bin", required=True, type=Path, help="Lean 4.33.1 bin directory")
    cli.add_argument("--packages", type=Path, help="Matched Lake packages or restored binary libraries; otherwise use the inherited LEAN_PATH")
    cli.add_argument("--lean4lean", type=Path, help="Independent checker built for Lean 4.33.1")
    cli.add_argument("--exports", type=Path, help="Write the solution export, fixed challenges and comparator configs to this directory")
    cli.add_argument("--judge-bin", type=Path, help="Run the sandboxed Linux comparator (tested with Lean 4.36.0); requires --exports")
    cli.add_argument("--receipts", type=Path, default=ROOT / ".punchline-receipts",
                     help="Parent for fresh, retained runs (default: .punchline-receipts next to this script)")
    args = cli.parse_args()
    if args.judge_bin and not args.exports:
        cli.error("--judge-bin requires --exports")
    bin_dir = args.lean_bin.resolve()
    suffix = ".exe" if os.name == "nt" else ""
    lean = bin_dir / ("lean" + suffix)
    native = bin_dir / ("leanchecker" + suffix)
    second = args.lean4lean.resolve() if args.lean4lean else None
    with receipt_directory(args.receipts) as work:
        search = [str(work)]
        if args.packages:
            for dep in sorted(args.packages.resolve().iterdir()):
                if dep.is_dir():
                    lake = dep / ".lake/build/lib/lean"
                    search.append(str(lake if lake.is_dir() else dep))
        else:
            search.extend(s for s in os.environ.get("LEAN_PATH", "").split(os.pathsep) if s)
        env = dict(os.environ, LEAN_PATH=os.pathsep.join(search), LEAN_SYSROOT=str(bin_dir.parent),
                   PATH=str(bin_dir) + os.pathsep + os.environ.get("PATH", ""))
        version = call([lean, "--version"], work, env)
        if "version 4.33.1," not in version:
            raise ValueError(version)
        for mod, expected in UPSTREAM.items():
            rel = mod.replace(".", "/") + ".lean"
            data = pinned_bytes("google-deepmind/formal-conjectures", PIN, rel, expected)
            dest = work / rel
            dest.parent.mkdir(parents=True, exist_ok=True)
            dest.write_bytes(data)
        (work / "APCILeanAudit").mkdir()
        shutil.copyfile(ROOT.parent/"corpus/Interface.lean", work/"APCILeanAudit/Interface.lean")
        for mod in ("IUsedLeanToProveRH", "PvsNPDoubleFeature"):
            shutil.copyfile(ROOT/(mod+".lean"), work/(mod+".lean"))
        modules = ["APCILeanAudit.Interface", *UPSTREAM, "IUsedLeanToProveRH", "PvsNPDoubleFeature"]
        for mod in modules:
            if mod in CONTROLS:
                check_controls(lean, work, env, mod)
            path = Path(mod.replace(".", "/"))
            output = call([lean, "-j", "2", "-o", path.with_suffix(".olean"), path.with_suffix(".lean")], work, env)
            call([native, mod], work, env)
            if second:
                call([second, "-v", mod], work, env)
            print(f"Passed {mod}", flush=True)
            if mod == "PvsNPDoubleFeature":
                print(output.strip(), flush=True)
        (work / "Guard.lean").write_text(PROBE, encoding="utf-8")
        call([lean, "Guard.lean"], work, env)
        if args.exports:
            exports = work / "exports"
            write_exports(lean, work, env, exports)
            shutil.copytree(exports, args.exports, dirs_exist_ok=True)
            if args.judge_bin:
                judge_exports(exports, args.judge_bin)
    print("All requested checks passed.", flush=True)


if __name__ == "__main__":
    try:
        main()
    except UnexpectedAcceptance as exc:
        print(exc, file=sys.stderr)
        sys.exit(3)
