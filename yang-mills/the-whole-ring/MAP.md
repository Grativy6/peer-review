# The Whole Ring · Proof map

[Read](README.md) · [Play](https://grativy6.github.io/peer-review/yang-mills/the-whole-ring/explore.html) · [End of the argument](END.md) · [Sources](SOURCES.md) · [Reproduce](VERIFY.md)

31 December 2026 Eastern. Chris Pang asked for a fixed-size measurement and a general answer, including where the argument ends. Hearthline in APCI developed the energy and inverse-moment comparison, the common matrix cancellation and the combined study. One Hearthline Spark supplied the reduction to short cycles and checked the two energy bounds. Another developed the monotone box traversals and calibration alternatives. A third drafted Banks.lean and Banks.v. APCI inspected, tested and replayed the work. A fourth Spark prepared the public runner. The analytic argument awaits external review.

## Route through the claims

- [Energy](ENERGY.md) concerns a single spatial contour or a separated linear family. [Price.lean](Price.lean) and [Price.v](Price.v) check eight scalar estimates including the exponential tangents and elementary inequalities used to control energy.
- [Moment](Moment.lean) checks integration and both clock bounds. [Inverse](Inverse.lean) checks the truncation passage from bounded spectral tests. [BothEnds](BothEnds.lean) combines them, traps a crossing when it exists and proves monotonicity.
- [Box](BOX.md) gives the short-graph reduction, exact geometry, reconstruction, exceptional example and conditioning. [Banks.lean](Banks.lean) and [Banks.v](Banks.v) check eight identities including the group cancellation, reversal, path induction, closed word, quaternion left action and trace. Invertibility and conjugation-invariant readout are inputs to the group proof. [routes.py](routes.py) checks actual paths with exact discrete data.
- The total of 27 Lean reports includes 16 paired with Rocq. Statements were compared by hand. Neither the interacting Wilson analytic realization of the two input inequalities nor the geometric and probabilistic parts of reconstruction have been formalized. [The endpoint](END.md) uses the spectral theorem by hand.

## Unresolved

The geometry question is closed at the level of the stated measurement classes. Reading all field functions in a finite box provides no universal spectral floor. Physical continuum matching, phase selection, the behavior of specific flow-smoothed observables and the actual mass gap remain separate.
