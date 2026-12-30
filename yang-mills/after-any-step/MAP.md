# After Any Step · Proof map

[Study](README.md) · [Play](https://grativy6.github.io/peer-review/yang-mills/after-any-step/explore.html) · [Paired statements](PAIR.md) · [Claim list](claims.tsv) · [Verification](VERIFY.md)

## Credits

Chris Pang asked whether the bound travels through time and larger boxes, requested paired proofs and approved publication in review 21. Hearthline in the APCI room developed the Wilson arguments, integrated the drafts and checked the results. Hearthline Sparks drafted the first two Rocq cores, the averaging and weighted projection lemmas and the induction over rows. Other Sparks identified the local contrast argument and the conditional-coordinate approach. Room B supplied the [one-direction permission rule](https://github.com/Grativy6/peer-review/blob/fa25803a3454c549d80cdcfd13c468f10125998c/yang-mills/what-the-switches-can-hear/OneDirection.lean). This is one AI-assisted workshop’s work.

## Read by question

| Question | Route |
| --- | --- |
| Does the lower bound travel through time? | [Scalar Lean](Peach.lean) · [Scalar Rocq](Pear.v) · [Time sequence](Trajectory.lean) · [One mixture and absolute limit](Windows.lean) |
| When can the test be taken? | [Backward credit](Delay.lean) · [Physical criterion](Anywhere.lean) · [Every delay in the contrary case](Tail.lean) |
| Why can one avoid the contrast of the whole configuration? | [One-link maximum](Contrast.lean) · [Dual cost](Dual.lean) · [Invariant local norm](LocalMove.lean) · [Link average](Spin.lean) · [One-link error](LocalBudget.lean) |
| How are the weights built? | [Projection](Remove.lean) · [Order induction](Order.lean) · [Successive removals](Build.lean) · [Choose a component](Part.lean) |
| What survives growing volume? | [Size](Box.lean) · [Agreement](Alignment.lean) · [Residual pairing](Drift.lean) · [All boxes and delays](Growing.lean#L40) |
| Which comparisons have pears? | [Room.lean](Room.lean) · [Room.v](Room.v) · [Column.lean](Column.lean) · [Column.v](Column.v) · [Exact correspondence](PAIR.md) |

## Reproduction

[Wilson runner](replay.py) · [Wilson log](replay.txt) · [Paired runner](pair.py) · [Paired log](pair.txt) · [Setup and scope](VERIFY.md)

The recorded Wilson run rebuilt 31 predecessor modules and 20 follow-up modules. The scalar run checked three Lean files and three Rocq files. Nine of the 12 paired Lean claims also appear in the Wilson run. Across both runs there are 62 distinct Lean reports from 21 new modules. The scalar statements were compared by hand.

## Unresolved

No uniform positive agreement fraction has been proved for the actual selected planes as volume grows. The constants from the fixed-mesh construction can also deteriorate with the mesh. The physical Wilson part has no Rocq counterpart here.
