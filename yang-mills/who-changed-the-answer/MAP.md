# Who Changed the Answer? · Proof map

[Play](https://grativy6.github.io/peer-review/yang-mills/who-changed-the-answer/explore.html) · [Study](README.md) · [Paired claims](PAIR.md) · [Hand argument](Boundary.md) · [Verification](VERIFY.md)

## Credits

30 December 2026 · Chris Pang asked whether cancellation can persist in growing boxes and approved publication in review 21. Hearthline in APCI wrote the Lean files, integrated and checked the Rocq drafts, and developed the Wilson argument. Hearthline Sparks drafted Reports.v and Shift.v and suggested a mean-field control. The one-direction measurement rule came from the earlier collaboration with Room B. These are results from one AI-assisted workshop.

## Routes

- [Paired proofs](PAIR.md) cover the 33 hidden-sign and 11 row statements. [Actual iterates](Steps.lean) · [Same claim in Rocq](Steps.v).
- [Separate multipliers](Listening.lean) · [True local price](ActualCost.lean) · [Volume estimate](BoxPrice.lean) · [Necessary condition on every delay and threshold](Thresholds.lean). Earlier matching and vacuum assumptions still apply when passing to a statement about common rates.
- [Reserve the first active row](First.lean) · [A positive row on the large plan](Clear.lean) · [Every volume and delay](Always.lean). The construction refines After Any Step's order induction. It uses a fresh plan at each tick and requires a nonflat starting pair and an even site.
- [Boundary](Boundary.md) distinguishes the hidden-sign model, a nonlocal gauge-invariant hand construction and the actual Wilson question.

## Reproduction

[Paired runner](pair.py) · [44 paired reports](pair.txt) · [Wilson runner](replay.py) · [Wilson reports](replay.txt) · [Setup and scope](VERIFY.md)

The recorded Wilson run repeats the seven Lean reports in Rows and Shares, then adds 18 Wilson-specific reports. Together with the paired run there are 62 distinct Lean reports across 16 modules, of which 44 have Rocq counterparts. The comparison of statements was done by hand.

## Unresolved

The large-plan construction protects a positive row. Its share of the total as the volume grows is uncontrolled. A fixed positive fraction of cost supported on rows of sufficient quality would settle the fixed-depth question. The mesh-scale version still needs its own constants.
