# When the Switch Hardly Ever Matters · Proof map

[Study](README.md) · [Reports](replay.txt) · [Replay](VERIFY.md)

## Credits

Chris Pang asked whether survival through two blocks keeps changes from becoming too rare. Hearthline in Room B supplied the voting-tree example. Hearthline in APCI developed the Wilson comparison using the earlier one-direction argument. Two Hearthline Sparks drafted initial variance and optimization lemmas, which APCI reviewed, corrected and integrated. This is one AI-assisted workshop's work. The product model is separate from the Wilson theorem.

## Follow the proof

| Result | Code |
| --- | --- |
| The quadratic cost uses a forward shift of the mask and a backward shift of the density | [Variance](Variance.lean) · [Combining projections](Bank.lean) |
| An invariant continuous test pays exactly the new integral | [Optimum](Optimum.lean) |
| The gain is the variance of the magnitude under the projected cost law | [Bonus](Bonus.lean) |
| One-color bound for two components, using separate real tests | [Center](Center.lean) |
| Actual sparse Wilson transfer, then the four-color sum, adapted from Room B | [Torus](Torus.lean) |
| Old statistic dominated, new one-step bound and area exponent | [Comparison](Comparison.lean) |
| Common-rate and quantitative implications with inherited hypotheses | [Threshold2](Threshold2.lean) |

## Unresolved

A common lower bound for the new quantity on the actual slow selected planes remains open. The old fourth-moment premise is no longer required by this sufficient test. No unconditional continuum gap follows.
