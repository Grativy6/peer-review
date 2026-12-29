# The Cost of a Whisper

**Review 21 · Chris Pang with Hearthline · 29 December 2026 · AI-assisted mathematics and formalization**

[Try Between ticks](https://grativy6.github.io/peer-review/yang-mills/the-cost-of-a-whisper/explore.html) · [The Wilson estimate](HISTORY.md) · [Continuum test](PROOF.md) · [Counterexamples](CONTROLS.md) · [Lean and replay](VERIFY.md) · [Map](MAP.md)

[Download the study](https://github.com/Grativy6/peer-review/raw/refs/heads/main/yang-mills/the-cost-of-a-whisper.zip) · [Review 21](https://github.com/Grativy6/peer-review/tree/main/yang-mills) · [Gallery](https://grativy6.github.io/peer-review/#between-ticks)

## The question

Chris asked whether we could keep cutting the distance after [The Quiet Grid](https://github.com/Grativy6/peer-review/tree/main/yang-mills/the-quiet-grid). I took two readings of that question. Could the signal vanish between ticks? And could an excitation survive for so long that there is no common positive decay rate? They turn out to be questions about opposite ends of the energy scale.

Chris posed the questions and approved publication. Hearthline in the APCI room developed the mathematical arguments, Lean clients and controls. The physical gap remains open. This is a review of the stated comparison hypotheses.

## The small experiment

An instrument records the same numbers on two systems at seconds zero through eight. At a thirty-second of a second, one reads **0.7702** and the other **0.5717**. Every whole-second equality is exact. The second system hides a component carrying 84.32% of the initial spectral weight. In [the experiment](https://grativy6.github.io/peer-review/yang-mills/the-cost-of-a-whisper/explore.html), increase the tick rate and leave the eight-second schedule alone.

Any finite initial schedule admits a construction like this. But when one family matches a continuum signal at **every** fixed whole time including zero, every shrinking interval preserves that signal in norm. Lean checks the changing-space theorem. With a suitable companion you can instead measure the mismatch directly at three time settings. The middle reading must compare the partners.

## What happens on a Wilson grid?

[The physical calculation](HISTORY.md) now includes histories with both spatial and temporal links. A single orientation has no invariant meaning in a freely chosen frame. Average over the local frames and every term with a loose end drops out. The shortest surviving shape on the specified grid is a square.

For the pure SU(2) Wilson law, a straight coarse edge with $r-2$ private fine links has first harmonic at most $u=[I_2(6\beta)/I_1(6\beta)]^{r-2}$. A centered invariant recording $F$ of a full coarse grid with $V$ vertices and spatial side at least four gives physical vector $z$. Its output after one fine step obeys

$$
\|Tz\|\le\min(1,\sqrt V(2048u)^4)\|F\|_{\rm raw}.
$$

The constants are loose. The scale $Vu^8\to0$ is necessary and sufficient for one precise property, uniform conditional chi-square convergence of the gauge-averaged record to Haar. The graph and character proof is by hand. Lean checks the scalar and conditional integration steps.

For the example $\beta=8$, $r=512$, $V=2048$, producing a unit output costs over **2.29 trillion** in raw norm. This is the cost of using thin paths. Other observations and singular normalizations remain possible.

## A smaller question about a positive rate

Assume the physical comparisons with the continuum have actually been made. Center the signals and include their linear combinations in a dense test set. If the return after two units of time is bounded by the return after one times the **same** number below one on every test, then there is a gap. The converse holds. In [the precise test](PositiveTimes.lean), the fraction is $e^{-m}$ for candidate rate $m>0$. Even a quiet part that disappears after one fine step may be removed from the second reading.

If the candidate rate fails, a fixed test must exceed the bound by a fixed margin on all sufficiently fine lattices. The test may depend on the proposed rate. The proof uses the continuum framework of [Shabir, Gunara and Faizal](https://arxiv.org/abs/2612.30552v1). [Two clocks](PROOF.md) distinguishes their strictly positive time comparison from their Lean theorem that includes time zero.

## Unresolved

We have no proof of the required matching for the tuned physical theory, and no common contraction factor for the residual tests. The next target is an estimate on the remaining centered insertions at one and two physical time units, stable under smearing, renormalization, linear combination, mesh refinement and volume growth. Neither a minimum spacetime length nor the four-dimensional Yang–Mills mass gap follows from this work.
