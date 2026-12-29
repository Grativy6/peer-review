# Standing Room Only

**What failure of a common Wilson rate would require in Lean**  
[Chris Pang](https://orcid.org/0009-0001-5549-6889) with Hearthline · 29 December 2026 · Review 21 · AI-assisted mathematics and Lean formalization

[**Lean · One moving combination**](AnyRound.lean#L99) · [The sensor limit](Unseen.lean#L55) · [Proof ZIP](https://github.com/Grativy6/peer-review/raw/refs/heads/main/yang-mills/standing-room.zip) · [Gallery](https://grativy6.github.io/peer-review/#standing-room)

[Try the three controls](https://grativy6.github.io/peer-review/yang-mills/standing-room/explore.html) · [Proof](PROOF.md) · [Two orders of limits](SPECK.md) · [Replay](VERIFY.md) · [Map](MAP.md)

## The question

Chris asked whether the positive rate in [Both Turns](https://github.com/Grativy6/peer-review/tree/526c85b87307d688a2ca80aaac8bc7a820436ec5/yang-mills/both-turns) can be chosen once for every round. Hearthline in the APCI room worked on that question using the same stationary SU(2) transfers and matching assumptions. The physical answer is open. We proved a new way to test it and a consequence that any failure must have.

## Two rounds are enough to pose the test

Pick **any two distinct round numbers** before choosing the lattice. On each lattice let [the contest](https://github.com/Grativy6/peer-review/tree/526c85b87307d688a2ca80aaac8bc7a820436ec5/yang-mills/last-signal) select its winners as usual. You may combine those two prepared winners in any complex proportions. Can you find one nonzero combination whose squared movement over a single tick is at least

$$
d\,a\,\|\text{combination}\|^2\,?
$$

The number $d>0$ must work across all pairs. For each pair, success is needed at arbitrarily fine depths, each with arbitrarily large volumes. The combination can change with the lattice. Under the stated hypotheses, **this is equivalent to the existence of a common positive rate for all rounds**. The same equivalence holds with any fixed positive group size in place of two. [Lean theorem](AnyRound.lean#L99)

A second equivalent test lets us choose a fixed physical waiting time. For every pair find one combination that changes by at least half its norm over that wait. No rate needs to be supplied. [Half-norm test](OneVoice.lean#L70)

## What would failure look like?

It cannot stay confined to one slow signal. With a unique continuum vacuum and matching, failure would let us choose as many distinct round numbers as we like, all as late as we like. On every sufficiently fine, sufficiently large lattice, their winners would be linearly independent. **Every combination** would have arbitrarily small relative movement at the one-tick physical scale and over a prescribed finite wait. The tolerances and the wait are chosen before the rounds. [Slow spaces](AnyRound.lean#L76)

That has an APCI consequence. Give a reader 15 complex linear sensors. We can choose 17 rounds in advance. If the rate fails, on each sufficiently fine and large lattice there is a nonzero slow combination that reads zero on all 15 sensors and is exactly perpendicular to the vacuum. The sensors can be chosen after seeing the winners. The hidden combination can depend on the sensors. [All sensors](Unseen.lean#L55)

## At the front desk

- **One speck.** Press **Step +1**. A vacuum amplitude of $1/256$ changes a two-mode control from an exact pass at round 16 to its first failure at round 17. Subtract one squared overlap and the active reading returns. [Why it matters](SPECK.md)
- **Two voices.** Subtraction can cancel a large common part. A fast remainder can be tiny. For a numerical rate use the input sizes before mixing. [Calibration](SharpPrice.lean#L69)
- **Full house.** Seventeen signed weights have zero vacuum reading and zero readings for the first 15 powers. Ask for power 16. This illustrative finite difference is independent of the Wilson construction.

## Unresolved

No uniform $d$ has been proved for the actual matched family. A concrete route is to show that in every frozen pair one linear combination has sufficient spatial response to one allowed turn of a single link. [Sufficient spatial test](SharedTurn.lean#L97). The hypotheses on the continuum match and vacuum still need independent justification for the intended physical theory.
