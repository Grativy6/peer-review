# Paired proofs · Who Changed the Answer?

[Experiment](https://grativy6.github.io/peer-review/yang-mills/who-changed-the-answer/explore.html) · [Mathematics](README.md) · [Proof map](MAP.md) · [Kernel log](pair.txt)

30 December 2026 · Chris Pang asked for Lean and Rocq on the growing-box question. Hearthline wrote the Lean files, integrated two Rocq drafts from Hearthline Sparks and wrote the remaining Rocq proofs. These share a research design. The two kernels check their own statements. Their correspondence is a human-readable comparison, with automated target-name checks.

## The claim seen from both systems

Both systems use real likelihoods and natural counts, with depth and delay starting at zero. A history carries two ordered real numbers. Each fork emits the left outcome followed by the right outcome and retains every duplicate. Lean quantifies over members in list lemmas and Rocq sometimes uses Forall. The membership and Forall readings express the same pointwise predicates. All totals count occurrences, never just distinct values. A scan is an inductive list relation where each occurrence can have its own offer. A bill is an inductive finite sequence of scans. Neither proof assumes independence of the tests.

| Lean / Rocq | Shared theorem names | What is checked |
| --- | --- | --- |
| [Reports.lean](Reports.lean) / [Reports.v](Reports.v) | state_invariant, column_masses, mixture_mass, row_account, mean_zero, lost_bounds, energy_strict, energy_bounds | Positive weights, product invariant, both column sums, multiplicities and exact loss accounting. Includes zero reports. |
| [Shift.lean](Shift.lean) / [Shift.v](Shift.v) | flip_left, flip_right, posterior_step, lazy_step, ratio_after_delay | Both one-coordinate flip inequalities, linear averaging, holding step and the common positive scaling factor. |
| [Twin.lean](Twin.lean) / [Twin.v](Twin.v) | averages, eigen, eigen_scaled, budget_upper, energy_live, same_delay | Actual posterior transition on histories, eigenfunction identity, worst-direction envelope, cancellation of the scale for positive depth. |
| [Forever.lean](Forever.lean) / [Forever.v](Forever.v) | geometric, long_lived, plenty, all_delays, forever | Explicit bound 4096/(n+1) for n at least seven. One cutoff precedes every delay. |
| [Readers.lean](Readers.lean) / [Readers.v](Readers.v) | price_min, one_offer, scan_bound, bill_bound, silent, any_reader | The local quadratic price and the universal upper bound for n readers with unrestricted per-occurrence real weights. |
| [Steps.lean](Steps.lean) / [Steps.v](Steps.v) | after_steps, actual_energy, real_window | The actual iterated function, its squared energy and the final vanishing statement with that denominator. |
| [Rows.lean](Rows.lean) / [Rows.v](Rows.v) | row_square, row_kept, all_rows, surviving_share, necessary | At each row the inequality holds for every real multiplier. Each sign is retained independently. Finite sums run from zero to n−1. |
| [Shares.lean](Shares.lean) / [Shares.v](Shares.v) | local_floor, vanishing_share | If energy is positive, total cost has a common positive relative floor and qualifying cost is paid, vanishing normalized response forces a vanishing qualifying fraction for every delay. |
| [Front.lean](Front.lean) / [Front.v](Front.v) | match_row, first_paid, late_rows, never_zero | A protected positive row and the individual price bounds rule out an exactly zero total. No volume-independent size of that row is assumed. |

## Boundaries and assumptions

The first six pairs of files give 33 theorem pairs about the hidden-sign model. Eleven more pairs give the row and share implications. Lean uses a finite sum on the actual Wilson link type when applying the row lemma. Rocq proves its natural-indexed finite counterpart. These 44 pairs do not include the Wilson analytic construction. The model's claim concerns keeping a lower bound on response relative to signal energy. It does not claim that the underlying bit is hard to recover from the whole history.

For real numbers Lean 4.36.0 reports subsets of propext, Classical.choice and Quot.sound. Rocq 9.3.1 reports the Stdlib real-number assumptions ClassicalDedekindReals.sig_forall_dec and FunctionalExtensionality.functional_extensionality_dep. See the [unabridged reports](pair.txt). The [runner](pair.py) compares the target lists and replays with leanchecker and rocqchk. Each proof was checked in its own system.
