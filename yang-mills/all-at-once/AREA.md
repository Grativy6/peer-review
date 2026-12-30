# A lower bound on lost area from one spatial slice

[Overview](README.md) · [How to pool links](PROOF.md) · [Exact Lean estimate](LastSlice.lean#L76) · [Scope](VERIFY.md)

## The question

Use the [Wilson family](https://github.com/Grativy6/peer-review/tree/20bb5a0ba3303940e4a00c25e4ae704761177000/yang-mills/the-long-clock/WilsonRun.lean) and the prepared signals of [Standing Room Only](https://github.com/Grativy6/peer-review/tree/20bb5a0ba3303940e4a00c25e4ae704761177000/yang-mills/standing-room/PROOF.md). A site $i=(l,v)$ has spacing $a=A/2^l$, coupling $\beta=4/u_l^2$ and spatial side $(v+2)2^l$ in lattice units. The side is even from depth one onward. Put $k=\lceil1/a\rceil$ and $P=T^k$. Write $x,y$ for the two prepared winners of fixed rounds $j<n$ on the same lattice. Define

$$
G(x,y)^2=\|x\|^2\|y\|^2-|\langle x,y\rangle|^2.
$$

For $G(x,y)>0$ we want $G(Px,Py)/G(x,y)$ uniformly below one. We use the authors' positive self-adjoint Wilson transfer and the unreduced action, with the stationary vacuum fixed by that transfer. The local estimates do not assume a gap.

## An estimate before taking limits

Take a nonzero combination $w$ of $x$ and $y$, and set $u=Pw\ne0$. This is a combination of the two **final** signals. Its continuous vacuum quotient is available because $k>0$. For one admissible grid, let $S(u)$ be the [sum of squared masked responses](PROOF.md). Define the charge

$$
\eta=\frac{S(u)}{4(1+\mathrm e)^2\|u\|^2}.
$$

The one-step estimate gives $\|Tu\|^2\le(1-\eta)\|u\|^2\le e^{-\eta}\|u\|^2$. For a positive self-adjoint transfer the sequence $\|T^s w\|^2$ is log-convex by Cauchy–Schwarz. Consecutive ratios are nondecreasing. The upper cap at step $k$ therefore applies to all earlier steps. Lean handles zero without dividing. We obtain

$$
\|Pw\|^2\le e^{-k\eta}\|w\|^2.
$$

To pass to area, subtract the projection of a second vector onto $w$. The area is the norm of $w$ times the distance of that second vector from the line of $w$. Contraction cannot increase the distance from the transformed line. Changing basis in the pair scales both areas by the same factor. The formal proof uses a division-free shear and explicitly checks the nonzero direction. Thus

$$
\frac{G(Px,Py)}{G(x,y)}\le e^{-k\eta/2}.
$$

[AreaStep](AreaStep.lean) · [LastSlice](LastSlice.lean)

The right side depends on the endpoint response, which must be estimated separately. A fixed positive charge on one finite grid does not guarantee any fixed amount along refinement.

### Why strict loss is guaranteed at a finite even site

If the starting pair has positive area, at least one of its members lies outside the vacuum line. The heat map is injective and fixes the vacuum, so that member stays outside the line. Its vacuum quotient is continuous and nonconstant. On a connected SU(2) link group there is an arbitrarily small single-link turn which changes it somewhere. At least one of the real or imaginary parts changes. Use that component's difference divided by one plus its supremum norm as its mask. The corresponding response is an integral of a nonnegative continuous square, positive on an open set of positive vacuum probability. All other turns may be identities and their masks zero.

This gives $\eta>0$ at that site, regardless of whether a limiting match is available. [PositiveMask](PositiveMask.lean) · [LiveGrid](LiveGrid.lean) · [StrictLoss](StrictLoss.lean)

### An alternative using many time slices

At each step $s$ one may choose a different direction in the current plane, a different sparse class and different masks. If the spatial reading on that direction pays for a fraction $d_s$ of its squared norm after the stated price, squared area contracts by at least the corresponding fractional loss. Iteration bounds the area ratio by $\exp(-\sum_s d_s/2)$. Unused steps receive charge zero. This proof permits an arbitrary sparse set, even on an odd lattice. [TickReceipt](TickReceipt.lean) · [BlockBill](BlockBill.lean#L45)

## The physical limits

The matching assumptions are those of [The Second Voice](https://github.com/Grativy6/peer-review/tree/20bb5a0ba3303940e4a00c25e4ae704761177000/yang-mills/the-second-voice/PROOF.md). They use a nonnegative self-adjoint continuum generator, unit vacuum, a total nonzero centered list, convergence of each listed lattice return at time one to a finite value and matching at fixed positive even times. The finite-first and separated-pair consequences assume a unique continuum vacuum. For the sharp numerical transfer we use the additional spacetime representation, identified time subgroup and boost conjugacies of the prior study.

Read “eventually at sites” as every sufficiently fine depth, then every sufficiently large volume at that depth. “Frequent sites” means arbitrarily fine depths, each with arbitrarily large successful volumes. Neither formulation requires uniform convergence in the labels or the ages.

### One rate for every partner of the first N winners

Let $F_j(t)=\operatorname{Re}\langle x_j,e^{-tD}x_j\rangle$ for the continuum list and
$b_N=\max_{j\le N}F_j(2N+6)/F_j(2N+4)$. Each $b_N<1$ by [Both Turns](https://github.com/Grativy6/peer-review/tree/20bb5a0ba3303940e4a00c25e4ae704761177000/yang-mills/both-turns/WINDOW.md). For any $b_N<c<1$ the older winner $x$ from any round through $N$ eventually satisfies $\|Px\|^2<c\|x\|^2$. This is a finite intersection over ages and their possible labels. The area contraction argument gives, on those very sites,

$$
G(Px,Py)^2\le cG(x,y)^2\qquad\text{for every partner }y.
$$

The partner need not even be a contest winner. This holds before any division by area. With the extra spacetime inputs the starting area for each fixed first round and sufficiently late partner rounds is eventually positive. [AnyPartner](AnyPartner.lean#L41)

### Separated pairs

Suppose a common $d>0$ gives $S(u)\ge d\,a\|u\|^2$ for some nonzero endpoint combination and grid on each successful site. Require arbitrarily late first rounds, each with arbitrarily late partners, each such pair succeeding on frequent sites. Which direction and grid succeed may depend on the pair and site. Since $ka\ge1$, the fraction of area retained is then at most

$$
\exp[-d/(8(1+\mathrm e)^2)].
$$

Under matching and vacuum uniqueness these successes force some positive common rate. For this implication it is enough to reason by contradiction. If the gap vanished, [the earlier limit theorem](https://github.com/Grativy6/peer-review/tree/20bb5a0ba3303940e4a00c25e4ae704761177000/yang-mills/the-second-voice/AreaLaw.lean) would force eventual nonflatness and area retention tending to one, even without boosts in that case. With the time and boost inputs we obtain the explicit spectral bound **$d/[16(1+\mathrm e)^2]$**. [LatePair](LatePair.lean#L111)

### One winner instead of a pair

There is a separate test on the individual winner $Y$ at the **start** of the block. Suppose $S(Y)\ge d\,a\|Y\|^2$ with $\|Y\|>0$. The one-step estimate and Cauchy–Schwarz give

$$
\operatorname{Re}\langle Y,TY\rangle\le
\exp[-d\,a/(8(1+\mathrm e)^2)]\|Y\|^2.
$$

A fixed $d>0$ on arbitrarily late rounds at frequent sites gives the spectral bound **$d/[8(1+\mathrm e)^2]$** from matching and totality, without a separate boost or unique-vacuum assumption for that implication. This uses the original one-tick contest. It can be harder to satisfy because only one signal is available.

If no gap exists, the combined reading of **every** admissible grid eventually falls below $d\,a\|Y\|^2$ simultaneously for all sufficiently late rounds, for every $d>0$. The analogous suppression for all endpoint combinations follows in the separated late-pair order. [ManyLinks](ManyLinks.lean#L76) · [SingleList](SingleList.lean#L78)

## Unresolved

We need a lower estimate of order $a$ for the normalized pooled response. The proof does not give that estimate. The charge in an admissible grid could be too small even for a moving signal. A failed grid search alone would leave the physical mass gap undecided.
