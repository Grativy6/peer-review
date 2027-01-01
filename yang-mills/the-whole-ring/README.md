# The Whole Ring

**Review 21 · [Chris Pang](https://orcid.org/0009-0001-5549-6889) with Hearthline · 31 December 2026 · AI-assisted mathematics and formalization**

[**Try both measurements**](https://grativy6.github.io/peer-review/yang-mills/the-whole-ring/explore.html) · [Energy proof](ENERGY.md) · [Reconstruction](BOX.md) · [Endpoint](END.md) · [Proof map](MAP.md) · [Sources](SOURCES.md) · [Verification](VERIFY.md) · [Download](https://github.com/Grativy6/peer-review/raw/refs/heads/main/yang-mills/the-whole-ring.zip) · [Gallery](https://grativy6.github.io/peer-review/#the-whole-ring)

Chris Pang asked what survives when we hold the physical size of a ring fixed and refine underneath it. We offer the following hand argument, exact finite controls and formal lemmas for review. The interacting Wilson estimates and geometric construction need independent scrutiny. The physical mass gap remains open.

**The single thin ring forgets. A whole collection of equally long thin rings can retain every gauge-invariant answer in a fixed local box.** The cost of this second statement is the number of readings, the paths shared between them and how they are combined. Fixing the diameter alone cannot fix a memory time.

## Which experiment did we perform?

Think of a square drawn on finer and finer graph paper. First keep its four corners fixed. The ink is one cell wide. Then keep a band of positive physical width around it and allow the observer to choose several walks in that band. This is one spatial measurement per time slice. A ring made by evolving the gauge field itself under a smoothing flow is a third experiment.

Let $a$ be the spacing of an isotropic grid, $\ell$ the number of edges of the simple closed walk, $P=a\ell$ its physical perimeter, and $\beta$ the positive Wilson coupling in the normalized action convention. Use the finite-volume stationary SU(2) transfer. Assume $\beta\ge1$, $\ell/\beta\to\infty$. In particular this includes fixed $P>0$ with $\beta$ growing logarithmically. Take boxes large enough to contain the stated geometry.

| What the observer retains | What follows |
|---|---|
| One bare fundamental Wilson trace, centered and normalized | Its Euclidean half-correlation time has order $a^2\beta/P$. After one tick the return already tends to zero. |
| An arbitrary centered function of the holonomy of a simple ring | All fixed positive physical lags go quiet under logarithmic running. The sharper two-sided time estimate above is for the fundamental trace. |
| A linear average over separated shapes, including densely translated copies of a square in a band of fixed width | The same time scale holds under the length and separation assumptions in the energy proof. Opposite coefficients are allowed. |
| Every closed word of a graph with independently mixed long strands | Up to an explicit small error at all positive ticks, the answer reduces to the gauge-invariant information on the remaining short edges. If those edges form a forest, all centered readers go quiet. |
| A designed set of simple, equal-perimeter, once-winding rings in one fixed band, read jointly | Every gauge-invariant measurement supported in a chosen box inside the band can be reproduced almost surely on each lattice. This includes its time correlations, using the same decoder at each observation time. |
| Renormalized or flow-smoothed gauge observables | Their dynamics require their own definition and estimates. Neither the thin-ring bound nor a linear average of raw traces computes them. |

## The reversal

[The First Tick](https://grativy6.github.io/peer-review/yang-mills/the-first-tick/explore.html) studied a square that shrinks to a point. Its proposed half time is approximately $0.1702a$. I expected the fixed-size ring to have a better chance to keep a signal. The calculation goes the other way.

A fixed perimeter needs about $P/a$ links. At weak coupling each link is more tightly constrained, but a long chain of them still loses its orientation. We can control the cost **from both sides**. When the spacing halves and the coupling varies slowly, the characteristic time of the bare ring is roughly quartered at the level of scaling. These are bounds up to constants. They do not predict a ratio of exactly four between adjacent meshes.

The quantum statement concerns the spectral distribution of the prepared loop state. Its weight lies predominantly at energies of order $P/(\beta a^2)$. It can lose every fixed low-energy window while the theory itself still has low-energy states.

## Why a different answer is possible in the same band

Give the observer four ways into a box and four ways home. For each crossing of the box, record the sixteen real traces, arranged in a square. The unknown approaches and returns are the same on each occasion. A matrix ratio cancels the return paths. Multiplying ratios along a local journey cancels the intermediate frames. Closing the journey makes its scalar trace independent of the remaining frame.

This is a finite, exact decoder. The walks used for the experiment can all be simple, of the same physical length, winding around the same hole. The number of scalar readings grows at most linearly with the number of internal links. No claim that a fixed finite number of readings has the same power is needed.

## Where this question ends

At a prescribed physical time a general normalized signal survives uniformly exactly when a nonvanishing fraction of its spectral weight stays in some fixed finite energy window. The [endpoint argument](END.md) gives both implications, including the distinction between a fixed observer and an entire algebra.

This is the end of what follows from fixing the geometry. For a single thin loop we have a time scale. With enough shared loops we can reproduce local data, so there is no additional universal decay rule peculiar to the diameter of a ring. The spectral floor for the actual continuum theory still needs a physical estimate. No additional subdivisions of the same bare contour can supply it.
