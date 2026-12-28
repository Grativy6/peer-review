# Replay Form 17∞

[The example](README.md) · [Proof map](MAP.md) · [Lean runner](replay.py) · [Finite diagnostics](check.py)

The [original Department proof](https://github.com/Grativy6/peer-review/blob/d6f2e0ca8a5e39380caccc7411059495b57c4334/universal-set/finished-math/FinishedMath.lean) is the only direct local dependency outside this folder. Keep it one directory above the follow-up. The ZIP includes that file. The runner checks its SHA-256 digest before compiling.

## What to run

[Open the interactive desk](https://grativy6.github.io/peer-review/universal-set/finished-math/receipt-for-the-receipt/explore.html) or launch `explore.html` from the [offline packet](https://github.com/Grativy6/peer-review/raw/refs/heads/main/universal-set/finished-math/receipt-for-the-receipt.zip). From the directory containing this README, run

~~~sh
python3 -B check.py
~~~

Use Python 3.10 or newer and a prepared [Mathlib checkout at d13f23b](https://github.com/leanprover-community/mathlib4/tree/d13f23b723b8a846827a245b89c10fc7d3f11612) with Lean 4.34.1. From the Mathlib checkout, with `STUDY` set to the absolute path of this folder, run

~~~sh
lake env python3 -B "$STUDY/replay.py"
~~~

In a shell with the same Lean toolchain and absolute compiler search paths for Mathlib and dependencies, `python3 -B replay.py` from this folder is sufficient. This is the method used on Dust. The runner creates temporary outputs and fetches nothing. It uses the standard Lean kernel with `--trust=0` and warnings treated as errors.

## Results on 28 December 2026

The original 17 reports and 29 named follow-up axiom reports passed under Lean 4.34.1. Each report had either no axiom dependencies or a subset of `propext`, `Classical.choice` and `Quot.sound`. The six follow-up files make no new axiom declarations. These results concern the stated formal model. No alternate kernel was used.

The standard-library Python checker enumerates the entire rule table on every possible current page in each small experiment. The count of policy tables for $n$ objects and $k$ steps is $2^{2^n(2^k-1)}$.

| Original items | Rounds | Policies checked |
|---:|---:|---:|
| 0 | 4 | 32,768 |
| 1 | 3 | 16,384 |
| 2 | 2 | 4,096 |
| 3 | 1 | 256 |

These 53,504 policy tables passed the fixed, repaired and deviation-coordinate checks. With 17 original items the checker tested all starting pages for nine combinations of two rules chosen from constant zero, constant one and parity. The Lean proofs allow arbitrary policies. No Python run is evidence of an infinite enumeration.

The desk was exercised at rounds 0, 1, 2, 3, 4 and 24, including an edited receipt, a rule depending on the previous decision, reset and the display limit. It illustrates two specified continuations for six future steps. The PENDING theorem is about all possible continuations.
