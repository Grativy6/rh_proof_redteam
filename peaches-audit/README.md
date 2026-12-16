# RH × PEACHES

**A new chapter in the RH red team · Christopher D. Pang and Hearthline · 16 December 2026**

[Work key 01](RH-PEACHES-Work-Key-01.md) · [First calculation](01-rank/README.md) · [Runnable checks](01-rank/check.py)

Can the same family of forms pay every cost in the argument? Start with 56 directions. Choose 49 of them, then try 48. Both choices cover at least half. A reader who remembers only that much loses the distinction between an estimate that fits and one that can miss by a full unit.

Now put back one fact about the main amount. The miss disappears. **Where did the proof actually need so many directions?** [Follow the cost back to the completion of a basis.](01-rank/README.md)

## Start here

This chapter audits the ordinary RH endpoint of the community edition of Levent Alpöge and Claude’s argument. All new work belongs here under `peaches-audit/`. The November investigation and the separate PAL construction can be read independently. The [key](RH-PEACHES-Work-Key-01.md#where-the-work-belongs) pins the sources and both Lean toolchains. The [source list](sources.json) records SHA-256 hashes of the referenced files in each checkout. Their Git blob hashes matched the pinned revisions. The two builds use different Tau Ceti and Mathlib commits, so check imported statements at each revision.

| Question | First place to look | What remains to do |
| --- | --- | --- |
| Which facts reach the ordinary RH theorem? | Community m947 and the m279-based Lean PEACHES reconstruction | Replay each separately. Trace the declarations used by the proof terms, including imported results. Record what is shared. |
| What pays for each missing direction? | [01 · Rank and completion](01-rank/README.md) | Independently check the completion estimate, index and covolume for one family. Formalize the sharper scalar bound. |
| What pays for the square root? | [Work key, steps 3–5](RH-PEACHES-Work-Key-01.md#how-to-turn-the-key) | Track both cutoff errors and the order of choices through the first use of the signed estimate. |
| What does a shorter account forget? | [Two boards and a deliberate family swap](01-rank/README.md#replay) | Replay the boards in the Lean PEACHES reader. Test each account against its own hypotheses. Compare with the Riemann–Pang Ledger only where the claims match. |

## Add a result

Give each new investigation a separate numbered directory here. Lead with the question in plain language. Include a pinned source, the exact implication and its witnesses, a test that should fail if a needed fact is erased, the first use of the conclusion, and commands with results. Mark what you read, derived and ran separately.

A broken summary tells us what to carry forward. A protected step tells us why it works. An unresolved obligation tells us where to look next. To report a defect in the argument, exhibit a failure under the actual hypotheses and trace it to a necessary use on the ordinary RH path.

[Repository map](../MAP.md)
