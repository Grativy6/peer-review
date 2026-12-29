# The Quiet Grid · Review 21

**Chris Pang with Hearthline · 29 December 2026 · AI-assisted mathematics and formalization**

[Try the faint signal](https://grativy6.github.io/peer-review/yang-mills/the-quiet-grid/explore.html) · [Physical argument](LINK.md) · [Scope and controls](LIMITS.md) · [Lean coverage](VERIFY.md) · [Map](MAP.md)

[Download this study](https://github.com/Grativy6/peer-review/raw/refs/heads/main/yang-mills/the-quiet-grid.zip) · [Earlier comparison](https://github.com/Grativy6/peer-review/tree/main/yang-mills/one-more-tick) · [Review 21](https://github.com/Grativy6/peer-review/tree/main/yang-mills) · [Gallery](https://grativy6.github.io/peer-review/#the-quiet-grid)

## Question and scope

Chris asked us to go after a common positive decay rate for the surviving directions after [One More Tick](https://github.com/Grativy6/peer-review/tree/main/yang-mills/one-more-tick). This note tests a particular choice of what to retain. It began with an apparent opportunity to meet a condition in [Shabir, Gunara and Faizal, equation (8.1)](https://arxiv.org/pdf/2612.30552v1#page=37). The result below has a restriction on the volume and the observation. The general rate remains open.

## Start without the terminology

Imagine recording a long row of changes of orientation by keeping just the final orientation. There are many microscopic ways to arrive there. Even if each step adds very little uncertainty, the combined turn can come close to uniform. Reading it very precisely might reveal almost nothing about the next slice.

In a lattice gauge theory, multiplying link matrices along a path combines these changes of orientation. Here we keep every long straight edge of a coarser grid. We ask whether combining all their products in an arbitrary way can find a slow signal missed by an individual loop.

**Our answer in the regime below is that even the best combination is weak.** There is a positive bound on the probability of leaving any small set of recorded configurations. At the same time, this recording can be nearly blind to low energy.

## The estimate

Use the pure, unmodified fundamental SU(2) Wilson law with dimension-normalized real trace, a periodic cubic spatial slice of side $N$ and fine time spacing $a$. Let $r\ge4$ divide $N$, with $N/r\ge2$. Record the $J=3(N/r)^3$ spatial link products of [the straight-path block map, Example G.7](https://arxiv.org/pdf/2612.30552v1#page=170) at one time. The same reasoning works for a selection of these paths, with $J$ replaced by the number selected.

Take an integer $n\ge1$ satisfying $2n^2\ge3\pi^2\beta$. Set

$$
\eta=\exp\!\left(6\beta-\frac{r-4}{16n^2}\right),\qquad
d=\sqrt J\,\eta .
$$

For $d<1$, the following bounds hold in the finite stationary lattice model by the [argument here](LINK.md). Let $S$ be its normalized physical one-step transfer and $C$ the closed subspace of centered gauge-invariant functions of the recorded slice, in ground-state coordinates.

* **The full output of the step.** For every $f\in C$, $\|Sf\|\le d\|f\|$. This includes nonlinear functions of the entire recorded grid. No independence of different regions of the equilibrium field is assumed.
* **All rare sets.** Write $\mu$ for the recorded marginal and $M_\ell$ for the true pair law at separation $\ell\ge1$ fine ticks. For any measurable set $B$ of recorded values of mass $p$, the outward probability is at least $(1-d)p(1-p)$. In particular for $0<p\le1/2$, the chance of leaving $B$ given that the first slice lies there is at least $(1-d)/2$. This includes every union of cells in any measurable partition of that record.
* **The whole measured slice.** Its centered jump form is at least $(1-d)$ times the variance in tick units. At separation $\ell\ge2$ one may replace $d$ by $d^2$ in these correlation, cut and form bounds.
* **Low energies.** The squared fraction of $f$ at energies through $E$ is at most $e^{2aE}d^2$. The fast measurement can miss the phenomenon we want to explain.

### A common constant, and its price

For a proposed physical rate $m>0$, $0<am\le1/2$, it suffices that

$$
r\ge4+16n^2\left(6\beta+\log\frac{4\sqrt J}{am}\right).
$$

Then $d\le am/4\le1/8$. Thus **7/16** is a common escape probability lower bound for small sets and **7/8** is a common lower bound on the measured jump-form quotient. The latter becomes $7/(8\tau)$ in physical units at comparison time $\tau=\ell a$. These are conservative witnesses, with no claim that they are optimal.

This condition eventually holds when $ar$ stays between fixed positive constants, $\beta=O(\log(1/a))$, the measured grid size $J$ grows at most polynomially in $1/a$, and $n$ is chosen minimally. The right side grows at most like $\log^2(1/a)$ while $r$ grows like $1/a$. The spatial volume may grow. For instance take $a=1/r$, $N=r^2$, $\beta=\log r$ and $m=1$. Then the physical side length is $r$. [LongPaths.large_example](LongPaths.lean) checks the size and error inequalities at $r=2^{19}$, $n=16$ by scalar bounds. This is an explicit example of the estimates, not a simulation or a physical calibration. For a fixed number of observed paths the estimate is independent of the surrounding volume.

## What survives this result?

Start with the finite row space of *One More Tick* at the tighter allowance $am/4$. Remove from each row its orthogonal projection onto $C$. Keep the span of the residual rows. It still contains the vacuum. Any vector orthogonal to these residual rows splits into a component in $C$ and a component orthogonal to the original rows. Each has transfer norm at most $am/4$ times its input norm. The combined column costs at most $am/2$. [Strip.surviving_test](Strip.lean) and [ResidualRate.residual](ResidualRate.lean) return the original one-rate test for the residual space. The image may have the same dimension as the original space.

The next target is therefore quite specific. Bound the one-step loss on the residual combinations that cannot be read from these straight products. In principle we can project off the conditional mean given the recorded grid. A separate numerical or analytic certificate is needed for that projection and the remaining lower bound.

## Unresolved

The number of recorded paths occurs explicitly. The paper requests uniformity across all required volumes on its actual matching trajectory. Arbitrary spatial growth, other block maps, smeared observables, boundary-conditioned variants, the earlier eliminated spaces and the whole complement of the single-slice insertion are not covered. A positive bound on a compression is not by itself exponential decay of the true dynamics over arbitrarily many time steps. [The control](LIMITS.md) shows why. We have not solved the tuned mass-gap problem or the continuum identification.

