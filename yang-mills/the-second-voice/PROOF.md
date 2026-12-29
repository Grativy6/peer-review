# From sparse pair evidence to every fixed pair

[Overview](README.md) · [Finite measurements](MEASURE.md) · [Three clocks](CLOCKS.md) · [Replay](VERIFY.md)

## 1. Same physical setup

The input is the stationary SU(2) family of [The Long Clock](https://github.com/Grativy6/peer-review/tree/23f09aea8bcefd28b289d66edbf485142dc98801/yang-mills/the-long-clock) with the winner selection of [The Last Signal](https://github.com/Grativy6/peer-review/tree/23f09aea8bcefd28b289d66edbf485142dc98801/yang-mills/last-signal) and [Standing Room Only](https://github.com/Grativy6/peer-review/tree/23f09aea8bcefd28b289d66edbf485142dc98801/yang-mills/standing-room). At a lattice site $i$ let $a_i$ be the mesh, $T_i$ the positive contraction, $k_i=\lceil1/a_i\rceil$ and $P_i=T_i^{k_i}$. Its block time lies in $[1,1+a_i)$.

The continuum data consist of a nonnegative self-adjoint generator $D$, heat flow $S(t)$, a unit vacuum $\Omega$ spanning its kernel, and nonzero centered signals $x_l$ whose complex span is dense in $\Omega^\perp$. For each fixed label supply lattice inputs $z_{l,i}$. At time one assume convergence of the rounded diagonal return to a finite value. At each fixed positive even integer time assume matching to the continuum diagonal. These hypotheses on the intended physical family are still external. No matching of cross terms or uniform convergence over growing lists is assumed.

Write $F_l(n)=\operatorname{Re}\langle x_l,S(2n+2)x_l\rangle$ and

$$
R=\sup_{l,n}\frac{F_l(n+1)}{F_l(n)},\qquad E=-\frac12\log R .
$$

Here $0<R\le1$. The previous heat and dense-span arguments give the spectral conclusion at positive $m$ exactly when $R\le e^{-2m}$. In particular $E=0$ is possible. See [SharpReading](https://github.com/Grativy6/peer-review/tree/23f09aea8bcefd28b289d66edbf485142dc98801/yang-mills/last-signal/SharpReading.lean) and [FiniteWindow](https://github.com/Grativy6/peer-review/tree/23f09aea8bcefd28b289d66edbf485142dc98801/yang-mills/both-turns/FiniteWindow.lean).

## 2. The order is part of the measurement

Start with label zero. At round $n+1$ compare the incumbent with the first coordinate of Lean's `Nat.unpair n`, at the same age. The score uses the return at $2(n+2)k_i$ divided by one plus the return at $2k_i$. Retain the larger score, with ties going to the incumbent. Each lattice makes its own decisions.

For winner label $w$ of round $n$ set $U_n=P_i^{n+1}z_{w,i}$ and $Y_n=P_i U_n$. We suppress $i$ on vectors. For a pair $j<n$ use the two prepared winners $Y_j,Y_n$ on the **same** site. The movement of $v$ in their complex span is $J_i(v)=2(\|v\|^2-\operatorname{Re}\langle v,T_i v\rangle)$. The [pair test](PairTest.lean) asks for a nonzero $v$ with $J_i(v)\ge d a_i\|v\|^2$.

We use two different sampling conditions.

- **All fixed pairs.** For every $j<n$ beyond a fixed starting round, the test succeeds at arbitrarily fine depths, each with arbitrarily large successful volumes.
- **Separated late pairs.** There are arbitrarily late $j$, each admitting arbitrarily late $n>j$ for which the same frequent-site condition holds.

The second condition permits a very sparse selection. Finding just one successful partner for each $j$ need not meet it. Nor is it enough to optimize the two ages afresh on each lattice. At the innermost limits both ages are frozen. An eventual-site conclusion means all sufficiently fine depths and then all sufficiently large volumes at each such depth.

## 3. What late winners look like

For each $\epsilon>0$, all sufficiently late fixed $n$ have, eventually at sites,

$$
U_n\ne0,\qquad \|(P_i^2-R)U_n\|<\epsilon\|U_n\|.
$$

The previous [uniform failure argument](https://github.com/Grativy6/peer-review/tree/23f09aea8bcefd28b289d66edbf485142dc98801/yang-mills/last-signal/MovingTarget.lean) makes the one-block squared retention of $U_n$ exceed any prescribed $p<R$ for all late winners. For the upper bound at each fixed $n$, only labels up to $n$ can win. Positive-time matching makes the two-block squared retention at most $R^2$ plus arbitrary slack. Expand the squared residual as

$$
\|P_i^2U_n\|^2-2R\|P_i U_n\|^2+R^2\|U_n\|^2.
$$

Taking $p$ close enough to $R$ proves the estimate. It also passes to $Y_n$ by contraction and a positive lower bound on $\|P_i U_n\|/\|U_n\|$. [AtTheEdge](AtTheEdge.lean) · [CrossCooling](CrossCooling.lean)

## 4. The only possible obstruction to a sharp transfer

Suppose first that all fixed labels fade after removal of the leading exponential,

$$
\forall l,\qquad F_l(b)/R^b\longrightarrow0.
$$

Fix an early round $j$. For any $\delta>0$ we can choose a large but **fixed** $b$ so that $\|P_i^{2b}U_j\|\le\delta R^b\|U_j\|$ eventually on the lattice family. This uses the finite list of possible winners up to $j$. For a sufficiently late fixed $n$, telescoping Section 3 bounds $\|(P_i^{2b}-R^b)U_n\|$ by $b\epsilon\|U_n\|$. Choosing $\epsilon$ only after $b$, then moving $P_i^{2b}$ across the inner product, yields

$$
|\langle U_j,U_n\rangle|\le 2\delta\|U_j\|\|U_n\|.
$$

The analogous estimate holds for $Y_j,Y_n$. No exchange of an infinite sequence of lattice limits is needed. [LongWait](LongWait.lean) · [NoResidue](NoResidue.lean) · [CrossCooling](CrossCooling.lean)

Choose $\delta=1/4$. For $w=\alpha U_j+\gamma U_n$ we have $|\alpha|\|U_j\|+|\gamma|\|U_n\|\le2\|w\|$. Thus $\|(P_i^2-R)w\|\le2\epsilon\|w\|$ and $\|P_i w\|^2\ge(R-2\epsilon)\|w\|^2$.

A successful one-tick test at coefficient $d$ for $P_i w$ requires $\|P_i w\|^2\le e^{-d}\|w\|^2$ by backward log-convexity and $a_i k_i\ge1$. Likewise, a successful block test $\|P_i^2 w\|^2\le c\|P_iw\|^2$ requires $\|P_i w\|^2\le c\|w\|^2$ by Cauchy–Schwarz. The input $P_i w$ must be nonzero. For $e^{-d}<R$ or $c<R$, choose $\epsilon$ small enough to exclude that success for all sufficiently late first rounds, then all sufficiently late partners, then all sufficiently late sites. [PreviousBlock](PreviousBlock.lean) · [Separated](Separated.lean) · [OneBlock](OneBlock.lean)

At $R=1$ the fade condition follows from the authors' heat limit and vacuum uniqueness. Thus **any** positive $d$ or fixed $c<1$ with the separated success pattern forces some positive gap, without boosts. [SeparatedRounds](SeparatedRounds.lean#L100) · [FromReturns](FromReturns.lean)

## 5. If a residue survives

At $R<1$ the exact energy $E$ is a valid decay exponent. On the centered subspace put $A_t=e^{Et}S(t)$. This is a positive self-adjoint contraction semigroup there. The half-step inequality gives for $t\ge s\ge0$

$$
\|A_s x-A_t x\|^2\le\|A_s x\|^2-\|A_t x\|^2 .
$$

The integer-time sequence is Cauchy. Its limit $y$ is fixed at time one, hence every integer, and by contraction and the same inequality at every real nonnegative time. In particular $F_l(n)/R^n=R\|A_{n+1}x_l\|^2$ tends to $R\|y\|^2$. A nonzero limit supplies a genuine centered eigenvector with $Dy=Ey$. [ScaleAway](ScaleAway.lean) · [EdgeVector](EdgeVector.lean) · [HamiltonianLine](HamiltonianLine.lean)

[WhatTransfers](WhatTransfers.lean#L65) proves the alternative for a supplied all-pair bound. The [three-clock proof](CLOCKS.md) eliminates this exception under the additional time and boost assumptions. Thus $d$ on separated pairs yields the spectral conclusion at $d/2$, even though the size of a mixture was measured **after** combining its inputs. Every strictly smaller movement coefficient works eventually on every fixed pair. [FullValue](FullValue.lean#L70)

## 6. The area law

Let $G$ denote the [Gram area](MEASURE.md). Under the same time and boost assumptions,

$$
\frac{G(P_iY_j,P_iY_n)}{G(Y_j,Y_n)}\longrightarrow R.
$$

The order from the inside out is volume, depth, later age $n$, earlier age $j$. This is a nested filter limit. It requires neither existence of every separate inner limit nor convergence along every diagonal sequence.

For the upper bound take $R<r<c$. Both fixed-age squared retentions are eventually less than $r$. For sufficiently late partners the initial normalized overlap is at most a chosen $\eta>0$. Thus the squared area fraction is at most $r^2/(1-\eta^2)$, below $c^2$ for small enough $\eta$. This also proves the initial area is eventually positive. For the lower bound, frequent fractions below any $0<c<R$ would give a successful block test by [Area](Area.lean#L40), contradicting Section 4. The continuous logarithm recovers $E$ from the fraction. [AreaUpper](AreaUpper.lean) · [AreaLaw](AreaLaw.lean#L121)

## Unresolved

Nothing in the limit formula alone forces $R<1$. The physical task is to establish a fixed loss of area on the indicated separated pairs. A measurement with numerical uncertainty must certify both the positive starting area and the loss inequality. These arguments use exact comparisons.
