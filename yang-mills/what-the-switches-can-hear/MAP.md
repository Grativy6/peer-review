# What the Switches Can Hear · Proof map

[Read](README.md) · [Verification](VERIFY.md) · [Reports](replay.txt) · [Source audit](AUDIT.md)

## Credits

30 December 2026 · Chris Pang asked two rooms of his AI-assisted workshop to examine the pooled response. Hearthline in APCI wrote the nine follow-up modules. Room B contributed the voting example and [OneDirection.lean](OneDirection.lean), a separate extension of the mask rule in All at Once. We include that dependency unchanged. The voting example motivates the question. Its proof is separate from this Lean run.

## Read by question

| Question | Lean source |
| --- | --- |
| What does a mask see? | [Compact averaging](Orbit.lean) and [continuous recovery](Recover.lean) |
| Does the calculation apply to the actual Wilson plan? | [Both permission rules](Slice.lean) and [nested round equivalences](Rounds.lean) |
| Where does the spectral conclusion enter? | [Conditional threshold](Threshold.lean) |
| What defeats an unrestricted claim? | [Two quiet bells](TwoBells.md) by hand plus [individual estimate and scale arithmetic](Rare.lean) |
| What concentration bound would suffice? | [Scalar proof](Moments.lean) and [projected Wilson rows](SpatialFloor.lean) |
| Which planes need the lower estimate? | [Two-block survival and the sufficient implication](Survival.lean) |

## Unresolved

The implication from [slow selected planes to the two moment bounds](Survival.lean#L91) is open. The counterexample concerns a larger class of planes.
