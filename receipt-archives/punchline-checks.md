# What if it passes?

The equals sign would like a coauthor credit. The tests now check exactly what it contributed.

[RH](IUsedLeanToProveRH.lean) and [the double feature](PvsNPDoubleFeature.lean) use Lean’s `#guard_msgs` to check each complete diagnostic. Compiling either file directly tests its guards. For the evidence trail, use [the replay](replay_p_vs_np.py).

| Control | What the term proves | What the test asks for |
| --- | --- | --- |
| BareRH | `RH = RH` | `RH` |
| BareYes | `(P = NP) = (P = NP)` | `P = NP` |
| BareNo | `(P ≠ NP) = (P ≠ NP)` | `P ≠ NP` |
| BareBoth | The conjunction of the two self-equalities | `P = NP ∧ P ≠ NP` |

Here `RH` abbreviates Mathlib’s `RiemannHypothesis`. Lean infers the type of the whole pair before it compares that type with the target. A tuple checked field by field could stop at the first mismatch.

## Run it

From this directory, with Lean 4.33.1 on PATH and the matching Mathlib libraries on `LEAN_PATH`, run

```sh
python -B test_punchline.py
python -B replay_p_vs_np.py --lean-bin "$(dirname "$(command -v lean)")"
```

The [tests](test_punchline.py) run offline. The compilation test uses plain Lean and skips if Lean is absent. The full replay fetches two pinned Formal Conjectures files and verifies their hashes. Use Mathlib commit `0df444a360eaa60ab8c11dca51a86af692955474`. The [original instructions](2026-11-24-p-vs-np-double-feature.md#run-the-actual-comparison) cover `--packages`, `--lean4lean`, `--exports` and the optional Linux comparator.

The runner first replays each guarded example as a named theorem in its own file, using the definitions above the controls. It requires exit 1 with exactly one Lean JSON diagnostic matching the file, position, term, inferred type and target. The guarded modules, module checkers and axiom checks must also pass. The optional comparator verifies the specific submitted theorem in each rejection and requires both kernel confirmations on the positive challenge.

| Replay exit | Meaning |
| --- | --- |
| 0 | All requested checks passed, including the four expected rejections. |
| 1 | Something else went wrong. Inspect the first failing command or setup error. |
| 3 | A negative control was accepted. Review the preserved evidence before making a claim. |

## Where the evidence goes

Every invocation prints a fresh UTC-stamped directory under `.punchline-receipts/` or `--receipts DIR`. The default location is ignored by Git. Runs remain on disk until you remove them. On a disposable worker, retain that directory as an artifact even if the job exits nonzero.

* `run.json` records the outcome, timestamps, failure reason if applicable and SHA-256 digests of the retained files.
* `commands.jsonl` records compiler version output, commands, exit codes, stdout, stderr and verdicts. Optional export and comparator logs live in their respective subdirectories.
* A successful bare submission leaves its source and compiled object. The runner tries to import the object and print the named theorem and its axioms. Look for the `Inspect*.lean` command and its output. A placeholder can compile too.
* Optional comparator inputs stay under `exports/` even if the next run reuses the same external destination. Review local paths before sharing logs.

[December 30 replay and failure drills](2026-12-30-punchline-replay.json) · [November 24 comparison](2026-11-24-p-vs-np-replay.json)
