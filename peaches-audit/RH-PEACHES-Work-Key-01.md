# RH × PEACHES · What does one missing direction cost?

**Work key 01 · 16 December 2026 · Chris Pang and Hearthline**

Opening plan for the red team. The starting calculation is reproducible below. The full Lean audit remains open. See [the first follow-up](01-rank/README.md) for what changes when we keep a stronger bound on the main amount.

> Can the very same family of forms pay all the costs that lead to the prime estimate? If a summary forgets which family supplied a bound, find the first inference that needs the missing information.

## Where the work belongs

Use [rh_proof_redteam at 61deb690](https://github.com/Grativy6/rh_proof_redteam/blob/61deb690b00cf7138deed8ab2b2dc1de84a7026b/RH-PROOF-WORK-KEY.md) as the base. Suggested branch `research/peaches-rh`, with new work under `peaches-audit/`. Preserve the November work and keep the independent [PAL construction](https://github.com/Grativy6/rh_proof_redteam/blob/61deb690b00cf7138deed8ab2b2dc1de84a7026b/pal-rh/CONSTRUCTION-KEY.md) separate. Use the other repositories as read-only references.

| Reference | What it supplies |
| --- | --- |
| [Community m947 · 9b603cc6](https://github.com/leanprover-community/riemann-hypothesis/blob/9b603cc61730eda8ae8ffdc9e7360f7f80b59931/src/Main.lean#L1-L9) | Target for ordinary RH. Pin the [lockfile](https://github.com/leanprover-community/riemann-hypothesis/blob/9b603cc61730eda8ae8ffdc9e7360f7f80b59931/lake-manifest.json) and [Lean 4.37.0-rc2](https://github.com/leanprover-community/riemann-hypothesis/blob/9b603cc61730eda8ae8ffdc9e7360f7f80b59931/lean-toolchain). Trace `riemannHypothesis` back through `New.grh`. |
| [Lean PEACHES · d3430071](https://github.com/Grativy6/lean-peaches/blob/d3430071bf481db836d098d479ef642915faedc8/RECONSTRUCTION.md) | Earlier reconstruction based on m279, with its own endpoint and [Lean 4.37.0-rc1](https://github.com/Grativy6/lean-peaches/blob/d3430071bf481db836d098d479ef642915faedc8/lean-toolchain). Much of the source is shared. Agreement counts as a comparison, never a second independent proof. |
| [CLEAN PEACHES · bd134aca](https://github.com/Grativy6/clean-peaches/blob/bd134aca92a3688b6ffb92d00bb3fa4daac3e0c4/pilots/math-shelf/README.md) | Read-only lookup and handoff. Preserve inputs, exact source lines, assumptions, missing facts and replay status. |

Use separate build directories. Record full commits, dependency revisions, source hashes, Lean versions and commands. If a source moves, retain the old record and issue a new one.

## First experiment · 49 out of 56

Both versions of `New.star_inequality` select at least $(1-4/b^2)N$ independent directions. In the [earlier calculation](https://github.com/Grativy6/lean-peaches/blob/d3430071bf481db836d098d479ef642915faedc8/New/Reduction/MainInequality.lean#L138-L165), half the dimension suffices because a separate estimate absorbs twice the error. The [current calculation](https://github.com/leanprover-community/riemann-hypothesis/blob/9b603cc61730eda8ae8ffdc9e7360f7f80b59931/src/New/Reduction/MainInequality.lean#L135-L194) uses seven eighths and pays an explicit 56. Mixing the two arguments provides a useful negative control.

Write $N$ for the target dimension, $n$ for the selected rank, $M$ for the main amount, $E$ for the size error, $I$ for the index allowance per dimension and $T=m\,\mathrm{totalRemainder}$ for the signed quantity being bounded. The final target here is $T\le E\log b$.

**Start one line before the main amount cancels.** Take $0<n\le N$, $M\ge0$, $E>0$ and $0\le I\le45E/2$. The covolume comparison gives

$$
N(M-3E)\le n(M-T+E)+2NI.
$$

Rearranging gives $nT\le(n-N)M+(n+3N)E+2NI\le(n+48N)E$. Keeping only these scalar hypotheses, the largest possible $T/E$ is $1+48N/n$. Equality is attainable in this reduced model by setting $M=0$, $E=1$, $I=45/2$ and taking equality in the comparison. Thus **$55n\ge48N$ is the exact condition for these hypotheses alone to force $T\le56E$**. The source rounds up earlier, using $nT\le49NE$.

| $N$ | $n$ | At least half? | Largest $T/E$ in the reduced model | Does 56 suffice? |
| ---: | ---: | --- | ---: | --- |
| 56 | 49 | Yes | $391/7$ | Yes |
| 56 | 48 | Yes | $57$ | No |
| 55 | 48 | Yes | $56$ | Yes, exactly |

The first two rows distinguish two states given the same answer to “at least half?” The third tests the cost of rounding early. These are scalar examples. The second fails the current rank guard. No claim is made that any row arises from admissible arithmetic data. Even a loss of the intermediate 56 matters to the next step only if the actual logarithmic allowance fails to cover it.

## How to turn the key

1. **Trace the witnesses.** Follow [enough_forms](https://github.com/leanprover-community/riemann-hypothesis/blob/9b603cc61730eda8ae8ffdc9e7360f7f80b59931/src/New/Reduction/ShortAndEnough.lean#L357-L369) to the [selected family](https://github.com/leanprover-community/riemann-hypothesis/blob/9b603cc61730eda8ae8ffdc9e7360f7f80b59931/src/New/Reduction/MainInequality.lean#L93-L129) and [integral_forms_long at its call site](https://github.com/leanprover-community/riemann-hypothesis/blob/9b603cc61730eda8ae8ffdc9e7360f7f80b59931/src/New/Reduction/MainInequality.lean#L157-L169). Identify the same data, translate set and family for rank, covolume and index. The source already passes a single family here. Inspect how its estimates were earned. Use a deliberate swap between two families as a control. Compare the actual hypotheses with a weaker record that has erased their shared identity.
2. **Try to break the translation.** Put the rows above on a [Lean PEACHES board](https://github.com/Grativy6/lean-peaches/blob/d3430071bf481db836d098d479ef642915faedc8/BOARD-TRANSLATION.md). Check that “at least half” cannot predict the 56 verdict. Restore $55n\ge48N$ and check all listed rows. Prove the general scalar lemma separately in Lean and independently rederive the geometric hypotheses or name the first step still unsupported. Test both original arguments with their own allowances.
3. **Follow the first use.** [Data.primeRemainder_le](https://github.com/leanprover-community/riemann-hypothesis/blob/9b603cc61730eda8ae8ffdc9e7360f7f80b59931/src/New/Reduction/OneSidedBound.lean#L52-L70) consumes the final bound. Verify the signs, centering terms, and common cutoffs against [totalRemainder_eq](https://github.com/leanprover-community/riemann-hypothesis/blob/9b603cc61730eda8ae8ffdc9e7360f7f80b59931/src/New/Reduction/PrimeSums.lean#L191). Check the imported Tau Ceti lemma at the locked revision. Confirm these dependencies by following proof bodies from the target in each build.
4. **Return to the square root.** [eventually_exists_data](https://github.com/leanprover-community/riemann-hypothesis/blob/9b603cc61730eda8ae8ffdc9e7360f7f80b59931/src/New/Reduction/Data/Existence.lean#L714-L726) chooses the least power of two at least $\sqrt{x}$. The [integer estimate](https://github.com/leanprover-community/riemann-hypothesis/blob/9b603cc61730eda8ae8ffdc9e7360f7f80b59931/src/New/Reduction/OneSidedBound.lean#L78-L101) uses its lower bound to divide the logarithmic cost by $m$. Replace that lower bound by $x^\alpha$ on paper and track the exponent through both cutoff errors. Identify which earlier constructions constrain $m$ as well. A weaker estimate from that substitution alone cannot prove a shorter chain impossible.
5. **If those steps hold, attack the order of choices.** In the [zero criterion](https://github.com/leanprover-community/riemann-hypothesis/blob/9b603cc61730eda8ae8ffdc9e7360f7f80b59931/src/New/Reduction/Zeros/Criterion.lean#L114-L146), one prime must work across the required twists in the box. Check that the estimate applies to that prime and that its eventual threshold is allowed to depend on the prime. Contrast “each character has a good prime” with “one prime works for every character.” Use the [Three and Five reversal](https://github.com/Grativy6/rh_proof_redteam/blob/61deb690b00cf7138deed8ab2b2dc1de84a7026b/pal-rh/prime-event-transfer.md) only to test a proposed change of weighting.

## Pilot check with CLEAN

The following input exercises two declared sufficient routes. It assumes the common scalar comparison and signs. “Double error fits” means $2(4E+2I)\le E\log b$. “Index bound” means $I\le45E/2$. A shared family means the estimates have been traced to the same objects at the same parameters.

Use [routes.json](01-rank/routes.json) or save the JSON below alongside the reader. Run `python3 -B gaps.py routes.json` using [the pinned CLEAN reader](https://github.com/Grativy6/clean-peaches/blob/bd134aca92a3688b6ffb92d00bb3fa4daac3e0c4/gaps.py).

```json
{
  "question": "Can this one family pay for the final remainder bound?",
  "scope": "One fixed set of data and one family. Two sufficient scalar arguments, all base signs assumed.",
  "routes": [
    [
      "same family",
      "at least half",
      "double error fits"
    ],
    [
      "same family",
      "at least seven eighths",
      "index bound",
      "log at least 56"
    ]
  ],
  "known": [
    "same family",
    "at least half",
    "index bound",
    "log at least 56"
  ],
  "sources": {
    "Tighter rank estimate": [
      "at least seven eighths"
    ],
    "Larger error allowance": [
      "double error fits"
    ],
    "Family identifier": [
      "same family"
    ],
    "Chain length": [
      "dyadic m"
    ]
  }
}
```

The mixed record stays open. Adding either the stronger rank fact or the double-error allowance completes a route. Removing the common family first keeps all three trials open. CLEAN reproduced all six outcomes. It evaluates the declared alternatives. It does not inspect the Lean sources or establish that a premise holds.

The following script checks those six outcomes and the scalar threshold for all 131,328 pairs with $1\le n\le N\le512$. Run beside `gaps.py` and `routes.json`.

```python
from fractions import Fraction as F
import json, subprocess, sys
from pathlib import Path
def report(data):
    return json.loads(subprocess.check_output([sys.executable, "-B", "gaps.py","-", "--json"], input=json.dumps(data).encode()))
base=json.loads(Path("routes.json").read_text())
for extra in ([],["at least seven eighths"],["double error fits"]):
    for linked in (True,False):
        row=base.copy()
        row["known"]=[x for x in base["known"]+extra if linked or x!="same family"]
        a=report(row)
        assert (a["state"]=="covered")==bool(linked and extra)
        print(linked,extra,a["state"],a["missing_alternatives"])
for N,n in ((56,49),(56,48),(55,48)):
    R=1+F(48*N,n)
    assert -3*N==n*(1-R)+45*N
    print(N,n,R,F(49*N,n))
count=0
for N in range(1,513):
    for n in range(1,N+1):
        R=1+F(48*N,n)
        assert (R<=56)==(55*n>=48*N)
        assert 8*n<7*N or R<=56
        count+=1
print(count,"exact cases")
```

## What to bring back

One readable derivation, a checkable negative control, a Lean file, and a receipt naming the revision, exact claim, proof dependencies, actual objects, source of every protection, scope, commands and remaining question. Keep a failed translation, a protected step, and an unresolved obligation distinct. Escalate a proposed defect only after checking its actual hypotheses and tracing its effect to the ordinary RH endpoint. If the step survives, preserve the reason and move to the next consumer.

**Starting status.** Source inspection, exact scalar arithmetic and six CLEAN route checks completed. Lean replay, the Rust board, independent checks of the supplier proofs and admissibility of any proposed witness remain future work.
