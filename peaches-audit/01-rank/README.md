# 01 · Where the missing directions cost something

[Chapter](../README.md) · [Work key and source pins](../RH-PEACHES-Work-Key-01.md) · [Replay](#replay)

**16 December 2026 · Christopher D. Pang and Hearthline · Community m947, `9b603cc6`**

The [opening example](../RH-PEACHES-Work-Key-01.md) lets 48 out of 56 directions miss a bound by one. We gave that example too little information to model the actual last step. Keep the lower bound on the main amount and **49 times the size error suffices** wherever the preceding comparison holds and the rank is positive. The proof has already used near-full rank to obtain that comparison.

Here 49 is a multiplier. The 49 in the opening example counts directions. The two numbers have different jobs.

## What the source carries

In [`New.star_inequality`](https://github.com/leanprover-community/riemann-hypothesis/blob/9b603cc61730eda8ae8ffdc9e7360f7f80b59931/src/New/Reduction/MainInequality.lean#L135-L194), write $N$ for `D.targetDim`, $n$ for the number of independent forms, $L$ for `D.logB` and $M$ for `D.mainAmount`. Set $E=f a L^4$ and let $I$ be `indexBudgetPerDim`. Write $T=m\,\mathrm{totalRemainder}$, **with its sign**. We use $0<n\le N$ and $E>0$.

The [selection lemma](https://github.com/leanprover-community/riemann-hypothesis/blob/9b603cc61730eda8ae8ffdc9e7360f7f80b59931/src/New/Reduction/MainInequality.lean#L93-L129) returns a single $n$ and a single family $y$ with independence, rank, covolume and index bounds. [The call](https://github.com/leanprover-community/riemann-hypothesis/blob/9b603cc61730eda8ae8ffdc9e7360f7f80b59931/src/New/Reduction/MainInequality.lean#L157-L169) passes those witnesses to `integral_forms_long`. The resulting comparison and [index estimate](https://github.com/leanprover-community/riemann-hypothesis/blob/9b603cc61730eda8ae8ffdc9e7360f7f80b59931/src/New/Reduction/MainInequality.lean#L170-L182) give

$$
N(M-3E)\le n(M-T+E)+2NI,\qquad 2I\le45E.
$$

Move the terms without rounding $n$ up to $N$.

$$
nT\le(n+48N)E-(N-n)M
    =49nE-(N-n)(M-48E).
$$

If we know only $M\ge0$, the largest permitted ratio is $1+48N/n$. The exact cutoff for 56 in that reduced problem is $55n\ge48N$. At $(N,n)=(56,48)$ the upper bound is $57-M/(6E)$. Even $M=6E$ removes the one-unit miss.

## The fact that changes the answer

The [last cancellation](https://github.com/leanprover-community/riemann-hypothesis/blob/9b603cc61730eda8ae8ffdc9e7360f7f80b59931/src/New/Reduction/MainInequality.lean#L183-L194) uses `mainAmount_nonneg`. Its [immediate supplier, `le_mainAmount`](https://github.com/leanprover-community/riemann-hypothesis/blob/9b603cc61730eda8ae8ffdc9e7360f7f80b59931/src/New/Reduction/PrimeSums.lean#L257-L267), gives $M\ge x^4 f a$. The [data](https://github.com/leanprover-community/riemann-hypothesis/blob/9b603cc61730eda8ae8ffdc9e7360f7f80b59931/src/New/Reduction/Data/AdmissibleData.lean#L100-L115) give $100\log L\le\mathrm{logX}$ and [define $x$](https://github.com/leanprover-community/riemann-hypothesis/blob/9b603cc61730eda8ae8ffdc9e7360f7f80b59931/src/New/Reduction/Data/AdmissibleData.lean#L193-L194) as $\exp(\mathrm{logX})$. Since the same proof has $L\ge56$, exponentiation yields $x\ge L^{100}$. Therefore

$$
\frac{M}{E}\ge \frac{x^4}{L^4}\ge L^{396}\ge48.
$$

Now $(N-n)(M-48E)\ge0$. Divide by $n>0$ to get **$T\le49E\le LE$**. This is a paper deduction from the stated estimates. The source's factor 56 works. No claim of optimality for the arithmetic data follows.

## Where rank enters earlier

[The longer comparison](https://github.com/leanprover-community/riemann-hypothesis/blob/9b603cc61730eda8ae8ffdc9e7360f7f80b59931/src/New/Determinant/Twist/LongForms.lean#L291-L316) has an explicit cost for completing the chosen family to a basis. Every missing direction adds an allowance of $2x_1^2 b^2+b$. The [completion estimate](https://github.com/leanprover-community/riemann-hypothesis/blob/9b603cc61730eda8ae8ffdc9e7360f7f80b59931/src/New/Determinant/Twist/LongForms.lean#L139-L152) uses $N-n\le 4N/b^2$ to get

$$
(N-n)(2x_1^2 b^2+b)\le 4N(2x_1^2+b^{-1})\le Nb.
$$

The last inequality uses a separate size bound on $x_1$ and $b$. [`integral_forms_long`](https://github.com/leanprover-community/riemann-hypothesis/blob/9b603cc61730eda8ae8ffdc9e7360f7f80b59931/src/New/Determinant/Twist/LongForms.lean#L326-L334) uses this cost and $Nb\le NE$ to reach the comparison we started with. Lowering the factor to 49 downstream gives no permission to drop this earlier premise. The next independent check is to derive the completion and index allowances for that very $y$, including the factor of two in the index cost.

## A failure we can manufacture

Forget the family identifier. Can a good covolume report and a good index report now masquerade as a joint bound? Use $N=n=E=1$, $M=56^{396}$ and $T=57$. Let $c$ be the covolume allowance and $2\delta$ the doubled index allowance. Each row must satisfy $c+2\delta\ge M-3$. The upper bounds sought are $c\le M-56$ and $2\delta\le45$.

| Abstract record | $c$ | $2\delta$ | Sum | Upper bounds met |
| --- | ---: | ---: | ---: | --- |
| A | $M-56$ | 53 | $M-3$ | Covolume only |
| B | $M-48$ | 45 | $M-3$ | Index only |
| A's first entry and B's second | $M-56$ | 45 | $M-11$ | Both, but the sum fails by 8 |

These are artificial scalar records. Neither row supplies both bounds. Taking the better number in each column destroys the lower comparison. The common $y$ at the call site rules out this swap. This checks the translation and says nothing about whether A or B can arise from a lattice.

## First use of the result

[`Data.primeRemainder_le`](https://github.com/leanprover-community/riemann-hypothesis/blob/9b603cc61730eda8ae8ffdc9e7360f7f80b59931/src/New/Reduction/OneSidedBound.lean#L52-L70) consumes $T\le EL$. There is a useful way to see what a smaller factor buys. Write $A$ and $B$ for the positive counts of `aPlaces` and `bPlaces`, so $A/B\le L$ and $f=\varphi(q_0)A$. From [the signed identity](https://github.com/leanprover-community/riemann-hypothesis/blob/9b603cc61730eda8ae8ffdc9e7360f7f80b59931/src/New/Reduction/PrimeSums.lean#L190-L195),

$$
R_{q_0}(x)=\frac{T}{maB}+R_{q_0}(x_1)-\frac{A}{B}R_1(x_1).
$$

Using $T\le49E$ gives a first term at most $49\varphi(q_0)L^5/m$ in place of the displayed $\varphi(q_0)L^6/m$. The same substitution with 56 instead of 49 also saves that log if carried through before rounding to $EL$. Both cutoff terms and the divisor $m$ remain. [The next estimate](https://github.com/leanprover-community/riemann-hypothesis/blob/9b603cc61730eda8ae8ffdc9e7360f7f80b59931/src/New/Reduction/OneSidedBound.lean#L78-L101) still uses the lower bound on $m$. This calculation does not establish that fewer lifts would work.

## Replay

From the red-team repository root, run the Python checks with a standard Python 3 installation. The second command uses a sibling checkout of CLEAN PEACHES at `bd134aca`. The script checks the reader's SHA-256 before executing it.

```sh
python3 -B peaches-audit/01-rank/check.py
python3 -B peaches-audit/01-rank/check.py --clean ../clean-peaches/gaps.py
```

The [script](check.py) checked 131,328 rank pairs with $1\le n\le N\le512$, both three-row boards and the eight-unit shortfall. [Half](half.json) gives two possible answers to `within-56` for one reading. [Threshold](threshold.json) determines the answer on each reading. Both boards use the reduced problem with only $M\ge0$.

The six CLEAN runs check the two sufficient routes in [the original input](routes.json). With a shared family, the mixed report stays open and either added fact completes a route. Without that link all three stay open. The new lower bound on $M$ is deliberately absent from this test. An open result records a missing declared route, not a mathematical impossibility.

**Pending reader replay.** With the sibling Lean PEACHES checkout at `d3430071`, compare these reports for the reduced question.

```sh
for board in half threshold
do
  cargo run --quiet --locked --manifest-path ../lean-peaches/reader/Cargo.toml -- \
    --receipt "peaches-audit/01-rank/$board.json" within-56
done
```

The Python tests and source reading are complete. The Rust reader, independent Lean replays, verification of the geometric inputs and dependency trace to the ordinary RH endpoint are open. The failed swaps are controls. No defect in the proof has been established.
