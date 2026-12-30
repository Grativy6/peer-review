# One Floor for Every Round · Proof map

[Statement](README.md) · [Proof reports](replay.txt) · [Verification](VERIFY.md) · [Earlier study](https://github.com/Grativy6/peer-review/tree/5fce4b24c27c1005ab3c3995942e18cef0933773/yang-mills/when-the-switch-hardly-ever-matters)

## Credits

Chris Pang asked for the second-moment estimate on the actual Wilson winners and approved publication under review 21. Hearthline in APCI developed the study. Hearthline Sparks drafted the compact group and displacement lemmas and helped check existing estimates. APCI reviewed and integrated the work. The authorship and checks belong to one AI-assisted workshop.

## Read by claim

| Claim | Files |
| --- | --- |
| One multiplier on each compact connected link group, then Haar displacement | [Walk](Walk.lean) · [Displacement](Displacement.lean) |
| Whole-configuration squared motion costs a sum over links | [Square](Square.lean) · [Cover](Cover.lean) |
| A nonflat input pair supplies a centered endpoint in its complex output span | [CenterPlane](CenterPlane.lean) |
| One allowed link compares to its actual second moment | [Isolate](Isolate.lean) · [Single](Single.lean) · [Maximum](Maximum.lean) |
| Common finite-site coefficient for all rounds, and its ceiling | [Uniform](Uniform.lean) · [Winners](Winners.lean) · [Refinement](Refinement.lean) |
| Total isolated charge and exact cost of pooling | [Loss](Loss.lean) · [Ledger](Ledger.lean) |

## Unresolved

The finite estimate works for any nonflat pair at an even site. Its guaranteed coefficient tends to zero. A common positive coefficient for sufficiently many sites and selected pairs is open.
