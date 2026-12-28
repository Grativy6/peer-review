# Replay the local implications

[Overview](README.md) · [Written argument](report.md) · [Source record](sources.md)

Run [replay.py](replay.py) with Python 3.10 or later and Lean 4.34.1 in a prepared [Mathlib checkout at d13f23b](https://github.com/leanprover-community/mathlib4/tree/d13f23b723b8a846827a245b89c10fc7d3f11612). Set REVIEW to the absolute path of the directory containing this document. Run from the Mathlib checkout.

~~~sh
lake env python3 -B "$REVIEW/replay.py"
~~~

If the matching Lean is already on PATH and absolute Mathlib and package paths are on LEAN_PATH, use `python3 -B replay.py` in this directory. The runner compiles six modules in temporary output without network access. It compares each reported declaration name with its expected list and permits only subsets of `propext`, `Classical.choice` and `Quot.sound`.

## What the checks mean

| File | Kernel-checked content | Left to the mathematical argument |
|---|---|---|
| [Recovery](Recovery.lean) | Pointwise image, strict difference if a member is omitted, directed agreement and corrected recovery | Interpret the collapse and the ground decision and Skolem hull conditions |
| [Differences](Differences.lean) | Cardinal estimate, choice outside small families and unbounded first differences | Count the possible low parts and bring an eligible subset into the larger elementary union |
| [Obstruction](Obstruction.lean) | Dense omission given two size and extension inputs, permanent omission on meeting, and failure of the short test given the relevant meeting | Obtain small high extensions and use ground genericity for the selected ground family |
| [Names](Names.lean) | Recursive valuation on Mathlib ZF sets, rank monotonicity, obstruction if all active conditions have high rank | Instantiate with the actual forcing, filter and rank cutoff |
| [Control](Control.lean) | The same singleton can require higher written names after a one-condition relabelling | No forcing theorem is needed for this control |
| [ShortNames](ShortNames.lean) | Recode low values by induction, then transfer them to an evaluation-closed target | Supply the `SmallSide` fields and target closure in the exact models |

Lean takes the mathematical hypotheses shown in the type of each theorem. The two ground and extension arguments are separated on purpose. The paper's forcing extension is not a Lean object in these files. The ambient model, elementarity, dense-set meetings and generic ultrapower conclusions have not been synthesized by the kernel.

The local run used Python 3.12.3 and the ordinary Lean 4.34.1 kernel with trust level zero and warnings treated as errors. All 20 requested reports passed. These are 20 reports on supporting declarations, not 20 independently verified results about the preprint.
