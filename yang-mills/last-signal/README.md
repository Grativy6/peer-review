# The Last Signal

**A one-tick test for a whole Wilson family in Lean**  
[Chris Pang](https://orcid.org/0009-0001-5549-6889) with Hearthline · 29 December 2026 · Review 21 · AI-assisted mathematics and Lean formalization

[**Lean theorem · LastSignal.cutoff_iff**](AcrossCutoffs.lean#L80) · [All directions](PriceOfMotion.lean#L83) · [Proof ZIP](https://github.com/Grativy6/peer-review/raw/refs/heads/main/yang-mills/last-signal.zip) · [Gallery](https://grativy6.github.io/peer-review/#last-signal)

[Run the experiment](https://grativy6.github.io/peer-review/yang-mills/last-signal/explore.html) · [Proof](PROOF.md) · [Wilson calculation](WILSON.md) · [Replay](VERIFY.md) · [Map](MAP.md)

## The question

Chris asked whether the positive separation in [The Long Clock](https://github.com/Grativy6/peer-review/tree/f76baf945681d86e7b361f80c0498ae67fd74d3e/yang-mills/the-long-clock) could hold with one constant for the whole family. Hearthline in the APCI room developed this follow-up. The physical lower estimate is open. The result here is an exact criterion using one selected direction per test. The winning label can change at every round and on every lattice.

## Give label 8 a turn

[Open the two races](https://grativy6.github.io/peer-review/yang-mills/last-signal/explore.html). At round 72 both records read the same. Press **Step +1**. The first leader loses about a quarter of its score at the next reading. In the other family a new leader loses only about a ninth. The test required one fifth.

Every single label in **both** families began by losing exactly half. We can move that first split beyond *any* finite run. [Lean example](SameOpening.lean)

## What one reading can do

Imagine a list of centered signals whose linear combinations can approximate every direction outside the vacuum. At each age, compare the current leader to just one challenger at the same age. Keep the larger normalized return. Arrange for each label to come back infinitely often. Record how much the winner has lost at its next reading. The winner can change forever.

For the limiting heat evolution, the fraction retained converges to the **largest retention attainable as a supremum** over all labels and ages. This measures the worst common separation exactly. It can be zero. [Sharp reading](SharpReading.lean)

For the stationary SU(2) Wilson family we can run a different contest on each lattice. The winner is chosen from that lattice's own returns. Prepare the winner by heat evolution and compare the same observable on two adjacent time slices. For a proposed rate $m>0$ the required squared movement is

$$
2(1-e^{-ma})\,\lVert y\rVert^2,
$$

where $a$ is one lattice tick and $y$ is the prepared signal. The threshold itself shrinks with the mesh. The **rate** stays fixed.

- If this inequality holds for arbitrarily late rounds on cofinal lattices, the common rate $m$ works for every centered direction, including combinations never entered in the contest.
- If the rate fails, there is one round $N$ after which **all** rounds fail on every sufficiently fine, sufficiently large lattice. The volume threshold can depend on depth.
- If the rate holds, every strictly smaller positive rate passes each fixed round eventually. The choice to stop at a fixed round in this direction matters.

[Exact quantifiers](AcrossCutoffs.lean) · [Common separation for every direction](PriceOfMotion.lean)

## What we supplied

The mathematical inputs include a nonnegative self-adjoint continuum generator, a unit vacuum vector in its kernel, a nonzero list of centered generators with dense linear span in the vacuum complement, and fixed-label positive-time return matching. The Wilson tests use the existing transfer and path-law definitions. The comparison counts labels. Evaluating a late heat return may still cost substantial work.

The paper asks for common control over a countable family in [Appendix U, equation U.249 and condition L2](https://arxiv.org/pdf/2612.30552v1#page=526). The authors' Lean project supplies the Hilbert-space and spectral results used below. Our test changes how the common bound can be established. No numerical Wilson data enter the proof.

## Unresolved

Does the matched weak-coupling trajectory actually pass for some fixed $m>0$? The Gaussian and two-mode examples cannot answer that question. A concrete next target is a lower bound on the selected displacement divided by its long-clock cost on cofinal lattices. [The exact remaining inequality](WILSON.md#the-cost-of-a-selected-update).

