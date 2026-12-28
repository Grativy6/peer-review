# Replay the department's audit

[The joke](README.md) · [Front desk](https://grativy6.github.io/peer-review/universal-set/finished-math/explore.html) · [Lean](FinishedMath.lean) · [Runner](replay.py) · [Finite controls](check.py)

Open [the front desk](https://grativy6.github.io/peer-review/universal-set/finished-math/explore.html). The presentation uses excerpts of real output and a fictional approval stamp. It does not run Lean in your browser.

## Lean and Mathlib

Use Lean 4.34.1 with a prepared, trusted checkout of [Mathlib d13f23b](https://github.com/leanprover-community/mathlib4/tree/d13f23b723b8a846827a245b89c10fc7d3f11612). Set `STUDY` to the absolute path of this directory. From the Mathlib checkout run

~~~sh
lake env python3 -B "$STUDY/replay.py"
~~~

Alternatively, in a shell with that Lean release and an absolute `LEAN_PATH` for the compiled Mathlib and package dependencies, run `python3 -B replay.py` from this directory. The second method was used here. The runner checks the Lean version, builds the study with `--trust=0` and warnings treated as errors, and checks 17 named reports. It uses temporary output and invokes no network client. The caller supplies the pinned Mathlib environment.

| Observed dependencies | Names |
|---|---|
| No axioms | `consciousness_is_resolved`, `two_equals_three`, `accounts_department`, `resolved_iff`, `preserved`, `same_old_missing`, `no_final_catalogue` |
| Only propositional extensionality and quotient soundness | `keep_answers`, `on_file` |
| Those two plus classical choice | `no_fine_print`, `both_stamped`, `resolved_does_not_mean_yes`, `all_green`, `decoder_iff_empty`, `missing`, `how_many`, `seventeen` |

No new axiom is declared in the file. The seven axiom-free reports include the conditional joke. A theorem can use hypotheses even when the report is empty. The general stamp theorem uses classical logic.

After the main proof succeeds, the script requires a second process to import the file and accept the implication. It then asks a third process to accept the same reasoning as a proof of the bare equality. The runner requires a single type mismatch with the expected two types. Missing imports, timeouts or a successful proof of that equality do not count as a passing negative control.

## Python cross-check

With Python 3.10 or later run

~~~sh
python3 -B check.py
~~~

For each old size from zero to four, the script enumerates every assignment of a receipt bit to the old subsets. For four items that is 65,536 policies. It builds the actual complement of the filed pages and checks that toggling the new bit hits precisely that complement. At 17 items it tests three policies on all old subsets. The Lean equivalence covers every policy.

For the last-page construction it enumerates all 37,729 books with zero through two original items and zero through three labels. Each is tested with every possible choice of the original part. This finite exercise uses the same definitions as the proof. It does not independently validate any physical interpretation.

## Local run

Hearthline ran both scripts for Chris Pang on 28 December 2026 with Python 3.12.3 under Ubuntu 24.04. The browser checks included the hypothesis reveal, the rejected arithmetic claim, inversion from 3 selected items to 14 without changing any status marks, all three filing policies and the receipt toggle. The audit used the standard Lean kernel. No submission to Mathlib or second-kernel check is implied.
