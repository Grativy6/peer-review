# The Protected Share · What was checked twice?

[Study](README.md) · [Wilson integration](MAP.md) · [Replay instructions](VERIFY.md) · [Paired log](pair.txt) · [Wilson log](replay.txt)

The seven new pairs of files cover **29 corresponding claims**. In the first three, n counts the other reports when the crowd contains n+1. In the last four, the comparison variables are real numbers or real sequences, with natural indices. The two developments use the same mathematical argument. Correspondence was reviewed by reading the statements. The runner also checks the lists of names, order and report counts. No translation theorem is claimed.

| Lean | Rocq | Matched claims | What to look for |
|---|---|---|---|
| [Guard](Guard.lean) | [Guard](Guard.v) | guard_row_bounds, guard_bounds, guard_ratio_exact, guard_ratio_positive, guard_uniform | A strictly positive exact reading loses relative size uniformly over delay. |
| [GuardAnchor](GuardAnchor.lean) | [GuardAnchor](GuardAnchor.v) | projected_value, anchor_exact, anchor_pos, fraction_exact, pool_small | Sum out all other witnesses. The last squared change before delay is 36/25. |
| [GuardChoir](GuardChoir.lean) | [GuardChoir](GuardChoir.v) | scan_certificate, bill_certificate, anchor_dominates, whole_choir | All rows meeting one positive alignment threshold together have vanishing share against any pool at least as large as the anchor. |
| [Ratios](Ratios.lean) | [Ratios](Ratios.v) | sharp_row, strong_row, two_sided, price_share, floor_iff | Test one square, compare masses and prices, preserve an eventual floor uniform in time. |
| [Bridge](Bridge.lean) | [Bridge](Bridge.v) | erase_floor, by_erasure, blind_count | Transfer a uniform floor through two comparisons. Count the most mass a limited number of aligned rows can carry. |
| [Arc](Arc.lean) | [Arc](Arc.v) | slopes, accumulate, arc, density | A bounded log weight with a lower second-difference bound controls its first step. |
| [SumRate](SumRate.lean) | [SumRate](SumRate.v) | row_bill, summed, reaches | Allow different signs on different rows, sum their gains and compare with a target. |

Lean uses finite ranges and Rocq recursive partial sums. In both, the uniform floor means **one positive number and one cutoff, then every index beyond it and every finite delay**. For the crowd, both provers quantify over rows in the same history model. Numerical examples are separate.

## Scope

The 29 claims include 14 about the noisy crowd and 15 numerical comparisons used by the Wilson proof. Both kernels check their respective proofs. [The Wilson integration](MAP.md) uses a further 47 Lean reports. [Verification](VERIFY.md) lists the tools, prior results, assumptions and check commands.
