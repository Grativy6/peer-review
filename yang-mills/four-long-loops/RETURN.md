# A one-step return that survives the enlargement

[Overview](README.md) · [Four-loop recovery](PROOF.md) · [Kernel checks](MAP.md) · [Sources](SOURCES.md)

**Hand proof, with selected algebraic and Hilbert-space steps checked in Lean and Rocq.** Fix a finite periodic spatial lattice, the SU(2) action and stationary transfer from [the model](PROOF.md#model-and-geometry). Fix $\beta\ge1$. Use $P$ for the normalized real trace of one spatial plaquette with four distinct links, $f=P-\mu P$ for its centered version, $V=\|f\|^2$ and $J=\langle f,Sf\rangle$ in the one-slice probability law $\mu$. We show

$$
V\ \ge\ \frac{1}{50\beta^2},\qquad \frac{J}{V}\ \ge\ \frac1{7801}.
$$

The second inequality concerns **one** lattice tick. A positive lower bound on the return works in the opposite direction from the upper bound on long-time returns needed for a mass gap.

## 1. How much can one square fluctuate?

In a stationary segment with a slice on either side, condition on everything except one of the target's links. Use the tilted spherical coordinate $t$, $\kappa\le6\beta$, mean $\rho$ and $B_0=\mathbb E(1-t^2)$ from [the moment calculation](PROOF.md#one-link-moments). The plaquette is a unit linear functional of this link. Write $c$ for its axial cosine.

The integration by parts identity is

$$
\mathbb E[(1-t^2)g'(t)]=\mathbb E[(3t-\kappa(1-t^2))g(t)].
$$

Use $g=t$ to obtain $3-4B_0=\kappa\mathbb E[t(1-t^2)]\le\kappa B_0$. Use $g=t-\rho$ and subtract the score's value at $\rho$ to obtain $B_0\le(3+2\kappa)\operatorname{Var}(t)$. Each transverse variance is $B_0/3$ by symmetry. Therefore

$$
\operatorname{Var}(P\mid\text{others})
=c^2\operatorname{Var}(t)+(1-c^2)B_0/3
\ge \frac{3}{(4+\kappa)(3+2\kappa)}\ge \frac1{50\beta^2}.
$$

Also $1-B_0/3\le(3+2\kappa)B_0/3$. The conditional mean of $1-P^2$ is $c^2 B_0+(1-c^2)(1-B_0/3)$. Taking expectations and using total variance gives both the claimed variance floor and

$$
\mathbb E_\mu[1-P^2]\le(3+12\beta)V.
$$

## 2. An auxiliary vector for the joint law

In quaternion coordinates the neighboring-slice probability density relative to product Haar at both ends is

$$
dQ=w(x)w(y)K(x,y)\,d\nu(x)d\nu(y),\qquad K(x,y)=\exp(\beta x\cdot y).
$$

The dot product sums over spatial links. The positive weight $w$ includes the vacuum wave, half the spatial Boltzmann weight and the square root of the inverse leading transfer eigenvalue. Both marginals are $\mu$. The identity uses temporal gauge before restricting to gauge-invariant functions. The plaquette lies in that physical sector.

Allow the coordinates to range temporarily over Euclidean space. A real Hilbert feature vector for $K$ is given by the monomials $\Phi_\alpha(x)=\sqrt{\beta^{|\alpha|}/\alpha!}\,x^\alpha$. Finite-order derivatives converge in Hilbert norm locally uniformly, by the exponential series with polynomial factors in the indices. This suffices on every fixed finite lattice. All derivatives below act only on these features.

Take any polynomial $F$ in the 16 real coordinates of the four links whose restriction is $f$. Define

$$
X=\int w(x) f(x)\Phi(x)\,d\nu(x),\quad
Y=\int w(y) F(\beta^{-1}\partial_y)\Phi(y)\,d\nu(y).
$$

The differential operator has constant coefficients. Since $F(\beta^{-1}\partial_y)K=F(x)K$, we have $\|X\|^2=J$ and $\langle X,Y\rangle=V$. For $M=\|Y\|^2$, the product rule gives the exact identity

$$
M=J+\sum_{|\alpha|\ge1}\frac{z^{|\alpha|}}{\alpha!}
\mathbb E_Q[\partial^\alpha F(x)\,\partial^\alpha F(y)],\qquad z=1/\beta.
$$

To see the coefficient, after the first differentiation we have $F(x)K$. Applying the operator in $x$ to this product amounts to applying $F(y+z\partial_x)$ to $F(x)$ and then multiplying by $K$. Taylor expansion is finite. There is no derivative of the vacuum density. By equal marginals and the two-square inequality, each cross expectation is bounded above by its corresponding single-slice square.

Cauchy–Schwarz now gives $V^2\le JM$. To see why a uniform constant is possible, we need an extension whose first derivatives do not charge motion perpendicular to the sphere.

## 3. Two ways to extend the same observable

Take inverses on reversed links by quaternion conjugation, linear on the ambient space. This leaves the trace polynomial $P$ multilinear. Constant subtractions do not enter the following positive-order sums.

For $1\le\beta\le4$ take $F=P-\mu P$. The sum of squared derivatives with weights $z^{|\alpha|}/\alpha!$ at positive order is

$$
4z+24z^2+64z^3+64z^4\le156 z^2 .
$$

For $\beta\ge4$ use

$$
F=P\left(3-\tfrac12\sum_{j=1}^4|x_j|^2\right)-\mu P.
$$

This agrees with $f$ at unit links. The radial part of each first derivative cancels. The weighted positive-order sum becomes

$$
4z(1-P^2)+(16+32P^2)z^2+160z^3+624z^4+1152z^5+768z^6.
$$

The terms from degree two onward sum to at most $148z^2$ since $z\le1/4$. The first term has mean bounded by $4z(3+12\beta)V\le60V$.

### Reproducing the polynomial

For a linear block $L(x)=x$ and a cubic block $B(x)=|x|^2x$, contract the derivatives of two blocks at a unit vector with weights $z^{|\alpha|}/\alpha!$, including order zero. The resulting matrix is $aI+bxx^\top$.

| Pair | $a$ | $b$ |
|---|---|---|
| $L,L$ | $z$ | $1$ |
| $L,B$ or $B,L$ | $z$ | $1+2z$ |
| $B,B$ | $z+4z^2+12z^3$ | $1+8z+20z^2$ |

For the last row the first derivative is $I+2xx^\top$, the second applied to $h,k$ is $2[(h\cdot k)x+(x\cdot h)k+(x\cdot k)h]$, and the third replaces $x$ in that expression by the third argument. Summing the ordered squared tensors and dividing by the derivative order factorial gives the table.

The four-block contraction equals

$$
\frac{\prod_j(b_j+4a_j)-\prod_j b_j}{4}+P^2\prod_j b_j.
$$

With no identity slots the contraction gives $P^2$. With $k$ identity slots sum the squared quaternion scalar component over the four basis choices in one slot, obtaining one. Each of the other $k-1$ slots gives a factor four. For the second extension, square $3P-\frac12\sum_j B_j$, where $B_j$ denotes $P$ with slot $j$ replaced by its cubic block. By symmetry the four terms are $9(P,P)-12(P,B_1)+(B_1,B_1)+3(B_1,B_2)$. Subtract the zeroth order. [Bridge.lean](Bridge.lean) and [Bridge.v](Bridge.v) expand these scalar polynomials. The block identification above is by hand.

## 4. Consequence for the signal

As $J\le V$ and $z^2\le50V$, the two bounds on $M$ give at most $7801V$ and $7461V$, respectively. Consequently $V\le7801J$. The argument keeps every constant independent of the surrounding volume. It also implies $\|Sf\|\ge\|f\|/7801$.

Set $b=1/15602$. Let $w_*$ be the squared weight of $f/\|f\|$ in the spectral region $S\ge b$. The return is at most $b+(1-b)w_*$. Therefore $w_*\ge1/15601$. This region is $H_{\rm phys}\le\log(15602)/a$ at spacing $a$. Every unit centered triple reader has weight there at most $\|Sf_{\rm triple}\|^2/b^2$, which tends to zero. The centered normalized four-loop stack approaches the centered normalized plaquette, so its lower limit of squared weight there is at least $1/15601$.

The bound does not imply that any fixed physical energy window retains positive weight in the continuum limit. It locates a distinction that the missing fourth reading can erase.
