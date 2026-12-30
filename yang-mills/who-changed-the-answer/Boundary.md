# Where the model stops

**Hand argument · This page is outside the Lean and Rocq proof claims.**

[Question](README.md) · [Paired proofs](PAIR.md) · [Wilson result](Always.lean)

The hidden-sign model has an honest reversible step. The two likelihood columns divided by $5^n$ give probability laws $U,V$. Their mixture is $\mu$, and $f=(U-V)/(U+V)$. Sampling a new history after drawing the sign from its posterior has kernel

$$
P(x,y)=\mu(y)[1+f(x)f(y)].
$$

Thus $\mu(x)P(x,y)$ is symmetric and strictly positive. On the centered subspace $P$ is the rank-one operator $f\otimes f$. Adding half holding probability makes the step $(I+P)/2$ strictly positive as an operator, injective and reversible. It has a single constant vacuum, a slow eigenvector $f$ and eigenvalue $1/2$ on the remaining centered directions. Two independent copies give a plane on which every combination has the same retention. A change to a coordinate in one copy affects only that component of a linear combination. The same normalized upper estimate therefore holds on the plane, using $n$ readers per copy. This paragraph is a hand interpretation of the checked single-copy formulas.

The example does not have the Wilson action. In particular a generic latent-sign transition need not obey the mixed identity that makes sparse turns orthogonal. It would be a mistake to refute a Wilson lower bound with this example.

## A separate hand check with continuous links

This auxiliary construction asks whether the exact sparse identity itself forces an adequate charge. An audit Spark suggested a collective interaction on unit quaternions. Hearthline in APCI adapted it to gauge-invariant plaquette sums. The construction below is a hand argument outside the paired claims. The change in the interaction across time is essential.

Take $m$ edge-disjoint elementary squares on a periodic even cubic lattice. Such sets are described in [Two quiet bells](https://github.com/Grativy6/peer-review/blob/62d32d20b1a98e30c4de99da0530d433badfac15/yang-mills/what-the-switches-can-hear/TwoBells.md). Work first on their $4m$ links with product SU(2) Haar probability. Let $M(x)$ be the sum of half traces of the ordered plaquette products, with values in $[-m,m]$. For positive constants $b,c$ set

$$
K(x,y)=\exp\left\{\frac{b}{m}M(x)M(y)+c\sum_e x_e\cdot y_e\right\}.
$$

Here the dot product uses unit quaternion coordinates. The kernel is invariant under a common gauge transformation on both slices. It is **nonlocal across time**. Every selected square talks to every selected square on the next slice.

1. The continuous kernel on a compact space gives a compact self-adjoint operator. Its power series is a sum of positive feature kernels. In particular the $c$ term alone includes every coordinate monomial with positive coefficient. A vector with zero quadratic form is orthogonal to those polynomials and is zero by uniform polynomial density. Thus the operator is injective and positive. The strictly positive pointwise kernel makes the top eigenfunction strictly positive and simple. Indeed taking the absolute value never lowers the Rayleigh quotient, and strictly improves a real vector changing sign on sets of positive measure. Two independent top eigenvectors would violate this property. The unit positive eigenfunction $\Omega$ is gauge invariant.
2. Multiplying one designated link of each square by the central element $-I$ simultaneously in both slices reverses $M$ and preserves $K$. Hence $\Omega$ is even under this reversal. The set $M=0$ has zero measure since the disjoint half traces are independent continuous variables under Haar. Thus $\Omega\,\mathrm{sign}(M)$ is a centered unit vector.
3. Let $a>0$ be the Haar probability that one plaquette half trace is at least $1/2$. The event that all $m$ succeed has probability $a^m$. Testing its normalized indicator gives top eigenvalue $\Lambda\ge (a\exp(b/4-4c))^m$. Across opposite signs of $M$ the kernel is at most $\exp(4cm)$. Since $\|\Omega\|_1\le1$, the Rayleigh quotient of the signed vacuum for the normalized operator is at least $1-2(\exp(8c-b/4)/a)^m$. Choose $b$ large enough at fixed $c$ to make the base less than one. The spectral theorem on the gauge-invariant odd subspace gives an eigenvalue approaching one from below. The eigenfunction can be taken continuous. Two identical disjoint batches and a tensor product of their kernels give two independent slow directions. On unused links one may use the normalized product of the $c$ kernels alone, in their vacuum.
4. With both time neighbors fixed, the logarithm of the three-slice density is a sum of terms depending on one square or one link, plus terms independent of the middle slice. Two central links sharing no square have zero mixed difference. A fixed turn moving any quaternion by at most $\delta$ changes one half trace by at most $\delta$, since other factors act by isometries. Each wing changes in log by at most $(b+c)\delta$. For $\delta\le1/[2(b+c)]$ the opposite-turn price with $C=\exp(1)$ holds uniformly in $m$. One-link density contrast is also bounded independently of $m$ by ground-row integration.
5. Apply the abstract [one-color estimate](https://github.com/Grativy6/peer-review/blob/62d32d20b1a98e30c4de99da0530d433badfac15/yang-mills/when-the-switch-hardly-ever-matters/Center.lean) and the four-color partition. The normalized pooled reading on that eigenplane is at most $4(1+\mathrm e)^2(1-\lambda_m^2)$ for every subsequent delay, where $\lambda_m$ is its one-step eigenvalue. This tends to zero even though the sparse identity holds.

This rules out relying only on sparse cancellation, positivity and the indicated local turn price. The actual Wilson kernel couples matching temporal links, unlike the collective term above. Neither example constructs the selected continuum-matched Wilson winners. No novelty claim is made.
