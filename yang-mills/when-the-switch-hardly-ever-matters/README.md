# When the Switch Hardly Ever Matters

**Review 21 · [Chris Pang](https://orcid.org/0009-0001-5549-6889) with Hearthline · 30 December 2026 · AI-assisted mathematics and Lean formalization**

[Proof map](MAP.md) · [Verification](VERIFY.md) · [Download](https://github.com/Grativy6/peer-review/raw/refs/heads/main/yang-mills/when-the-switch-hardly-ever-matters.zip) · [Previous study](https://github.com/Grativy6/peer-review/tree/4ef1f6e09f0c3ed2593cf9f6ed9ecd4324b9bfe3/yang-mills/what-the-switches-can-hear)

One rare event can contribute a hundred times more to a mean square than to a squared mean. Can we keep the larger reading without overcharging the evidence? We give a quadratic cost for each test on the interacting Wilson lattice. [Lean checks the comparison](Comparison.lean) and [the resulting sufficient criterion](Threshold2.lean). The positive lower bound needed for the physical mass gap remains open.

## Can a signal survive while nearly every switch seems irrelevant?

**Yes in a family of product models.** Room B uses two disjoint voting trees. Each group of three votes sends its majority to the next level. At depth $d$ a leaf matters only when two sibling branches split at every level. That happens with probability $2^{-d}$. The old instrument squares the mean response. For each tree its total is at most $4(3/4)^d$, even if a weight of magnitude at most one can see every switch.

For one block let each leaf independently keep its vote with probability $1-2^{-d}$ and otherwise refresh it with a fresh fair vote. The two-step correlation gives the squared norm retained in one block. A leaf changes sign after two blocks with probability at most $2^{-d}$. Replace the leaves one by one. At each replacement the other leaves remain independent and fair. A union bound gives a root change probability at most $(3/4)^d$. Thus squared retention is at least $1-2(3/4)^d$. The second ratio is at least the first by self-adjointness and Cauchy–Schwarz. The trees are independent and centered, so this holds for every mixture in their plane.

Flips commute with this heat. The mean absolute flip difference cannot increase after the first block. For mesh $a_d=(7/8)^d$ the old endpoint score per unit squared endpoint norm divided by mesh is bounded above by

$$
\frac{4(6/7)^d}{1-2(3/4)^d}
$$

when the denominator is positive. At depth 60 each block retains over 99.9999% of the length and the scaled upper bound is below 0.0004. The [control](control.py) checks those rational inequalities, without enumerating a depth-60 tree. The model chooses its own mesh and a slowing heat operator. This hand example does not identify a Wilson winner.

## A different measurement on the actual Wilson family

Imagine a bell rings once in a hundred trials. Its average is $1/100$. Squaring the average gives $1/10000$. Squaring the individual contributions and then averaging gives $1/100$. Are we allowed to keep the bigger number? We have to prove the cost of that measurement on the actual slice.

Keep the [published rotations and permissions](https://github.com/Grativy6/peer-review/blob/4ef1f6e09f0c3ed2593cf9f6ed9ecd4324b9bfe3/yang-mills/what-the-switches-can-hear/Slice.lean). Write $w=\Omega^2$ for the density relative to product Haar probability $\nu$. For link $j$, $h$ is its fixed turn and $A$ is averaging over the closed group of turns this reader must ignore. For one real component $F$ of the profile, set

$$
g=w(F-F\circ h),\qquad q=\frac{w+\mathrm e\,w\circ h^{-1}}{1+\mathrm e},\qquad
D=\frac{Ag}{Aq}.
$$

Here $h$ acts by left multiplication. The shifted weight runs **backward**. Both $q$ and $Aq$ integrate to one. Average the signed density over the forbidden turns **before** taking its magnitude. Cancellations that the reader cannot distinguish still count.

For the probability law $(Aq)d\nu$ the two contributions are

$$
V_j=(\mathbb E|D|)^2,\qquad J_j=\mathbb E|D|^2,\qquad
\boxed{J_j-V_j=\operatorname{Var}(|D|).}
$$

Sum over links and the real and imaginary components to get $V,J$. The old orbit statistic $V$ is unchanged since $\mathbb E|D|=\int |Ag|\,d\nu$. The new $J$ is a **different test**. Instead of capping every mask by one, it charges a quadratic cost. Each test is continuous and bounded at a fixed cutoff. No common pointwise bound over all cutoffs is used.

## Why the price is valid

Let $p$ be the three-slice stationary density and let $f$ be a real mask on the middle slice. The score is $s=f-(p_-/p)f_-$, where the subscript means a backwards turn on that slice. For $C=\mathrm e$ the earlier opposite-turn bound gives $p_-^2\le C^2 p p_{--}$. A weighted square inequality and a Haar change of variables give

$$
\int p s^2\le(1+C)\left(\int w f^2+C\int w(f\circ h)^2\right)=(1+C)^2\int q f^2.
$$

Room B's one-direction rule makes the scores orthogonal within a color. Expanding the square of the prediction error minus the sum of scores permits the credit $2\int f g-(1+C)^2\int q f^2$ per row. The continuous invariant choice $f=Ag/((1+C)^2Aq)$ returns exactly $J_j/(1+C)^2$. Real and imaginary prediction errors can be tested separately. [Variance](Variance.lean) · [Orthogonality](Bank.lean) · [Optimizer](Optimum.lean) · [One slice](Center.lean)

The four colors together give, on the same Wilson transfer $T$ and represented vector $v$,

$$
V\le J\le 4(1+\mathrm e)^2(\|v\|^2-\|Tv\|^2).
$$

[Comparison.lean](Comparison.lean) uses this bound at the end of a block. For positive starting area and nonzero endpoint combination $v$, the area fraction is at most $\exp[-kJ/(8(1+\mathrm e)^2\|v\|^2)]$. The previous certified exponent used $V/16$ in place of $J/8$ with the other factors unchanged. The gain in that exponent is at least two when $V>0$. This compares two upper bounds on the same fraction. It does not change the physical decay.

## A check where every last bit can be counted

On independent fair signs with a fixed reading order, let each switch see its own sign and earlier signs. Uniform weights give $q=1$. Averaging the flip difference over later signs gives twice the corresponding martingale difference. The differences are orthogonal and sum to the centered signal. Thus $J=4\operatorname{Var}(F)$. For the indicator of the all-positive corner on $n$ switches the old share $V/(4\operatorname{Var}(F))$ is $n/(2^n-1)$. At ten switches it is $10/1023$, while the new share is one. This compares the **spatial statistics**. The Wilson price for a small SU(2) turn cannot simply be assigned to a full sign flip in another heat model.

## Unresolved

[Threshold2.lean](Threshold2.lean) keeps the original order of first round, later partner and site. With the stated matching and vacuum hypotheses it suffices to establish, on the required frequent pairs and sites, that if every direction survives both blocks to a fixed fraction below one, some nonzero endpoint combination and admissible plan satisfy $J\ge d\,a\|v\|^2$ with a common $d>0$. The separate result assuming the lower bound directly on frequent pairs yields the quantitative threshold $d/[16(1+\mathrm e)^2]$ under the earlier time and boost assumptions.

The fourth-moment requirement has disappeared from this route. What remains is an order-$a$ lower bound on **projected, price-weighted second moments**. In particular, cancellation inside forbidden orbits and the cost of the shifted density can still destroy the reading. Whether two-block survival controls rarity for the original Wilson masks remains open.
