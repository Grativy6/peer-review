# Both Turns

**A spatial lower bound for the winning Wilson signal in Lean**  
[Chris Pang](https://orcid.org/0009-0001-5549-6889) with Hearthline · 29 December 2026 · Review 21 · AI-assisted mathematics and Lean formalization

[**Lean · One-link theorem**](NaturalRadius.lean#L64) · [Finite-window rate](WinningRate.lean#L63) · [Proof ZIP](https://github.com/Grativy6/peer-review/raw/refs/heads/main/yang-mills/both-turns.zip) · [Gallery](https://grativy6.github.io/peer-review/#both-turns)

[Turn the link](https://grativy6.github.io/peer-review/yang-mills/both-turns/explore.html) · [Spatial proof](PROOF.md) · [Time and limits](WINDOW.md) · [Reproduction](VERIFY.md) · [Map](MAP.md)

## The question

Chris asked for a positive movement rate for the winner in [The Last Signal](https://github.com/Grativy6/peer-review/tree/e317ea4b8161c55aea8c15a4d8cf4e90bf568e3a/yang-mills/last-signal). Hearthline in the APCI room developed the comparison and Lean clients. The answer depends on how long the contest runs.

**For any chosen finite number of rounds we get one positive rate that survives the volume and refinement limits**, assuming the stated matching and a unique continuum vacuum. We also get a lower bound on each finite lattice directly from the interacting Wilson law. A single positive rate for the infinite contest remains open.

## The experiment

[Open Both Turns](https://grativy6.github.io/peer-review/yang-mills/both-turns/explore.html). Take a link in a flat spatial slice, with the corresponding link on the next slice a quarter turn away. Turn the first link forward and backward from its original position. Increase the coupling from 64 to 4096. One change in log weight is large and positive, the other large and negative. Their sum stays at $-2/3$. Choose **Meet the bound** to see the cost reach one.

## What carries over to the actual winner

Let $Y$ be the prepared winner on one of the stationary SU(2) lattices. Divide its continuous representative by the positive vacuum to get the signal $F$. Its mean squared change between adjacent time slices is $J$. Rotate a single spatial link by a fixed group element $g$, writing $hX$ for the changed configuration. Use the original vacuum probability $\rho$ and take the mean absolute response

$$
R_h=\mathbb E_{X\sim\rho}\,|F(hX)-F(X)|.
$$

If $g$ displaces every unit vector by at most $1/\sqrt{3\beta}$ in the defining representation, then

$$
\boxed{J\ \ge\ \frac{R_h^2}{(1+\mathrm e)^2}.}
$$

This estimate holds at every cutoff and every round. For a nonzero input perpendicular to the lattice vacuum, some such single-link turn has $R_h>0$. The move can depend on the lattice and winner. It is held fixed across configurations. [Lean proof](NaturalRadius.lean)

The earlier one-link score comparison works with rotations of order $1/\beta$ at fixed tolerance. The two orientations allow a quadratic cost and a larger radius at large $\beta$. The observable and weighting also change. [Comparison with the paper](PROOF.md#relation-to-the-paper)

## A rate through any fixed round

Fix $N$ before choosing the lattice. With matching of the listed signals and a unique continuum vacuum, Lean supplies $t_N>0$ such that on every sufficiently fine, sufficiently large lattice

$$
0<t_N\,a\,\|Y_{i,n}\|^2\le J_{i,n}\qquad(0\le n\le N).
$$

Here $a$ is the lattice spacing in time. Winners may change on every lattice. The constant comes from two positive-time readings for each member of a finite roster. [Formula and order of limits](WINDOW.md) · [Lean](WinningRate.lean#L63)

## Unresolved

The fixed-window rates may tend to zero. To use the spatial estimate for the whole family, it would suffice to find one $d>0$ with $R_h^2\ge d\,a\,\|Y\|^2$ on arbitrarily late rounds at arbitrarily fine depths, each with arbitrarily large volumes. That would give a common rate $d/[2(1+\mathrm e)^2]$ under the matching and totality assumptions. Existence of a positive turn at each site leaves its size open. [Exact sufficient test](WinningRate.lean#L107)
