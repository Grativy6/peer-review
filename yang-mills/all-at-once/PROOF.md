# How to add the responses without double counting

[Overview](README.md) · [Area and limits](AREA.md) · [Checks](VERIFY.md)

## 1. Put a slice between its neighbors

At fixed cutoff take the positive real symmetric Wilson slab kernel $K$ with vacuum $\Omega>0$ of unit norm and eigenvalue $\lambda>0$ against product Haar probability $\nu$. Let $T$ be the physical restriction of the kernel operator divided by $\lambda$. A continuous profile $F$ represents the signal $v$ when $v=\Omega F$ in unweighted $L^2$ coordinates. Its squared norm is the second moment of $F$ under the vacuum probability $\rho=\Omega^2\nu$.

Place a central configuration $x$ between two neighbors $y,z$. The density with respect to three product Haar copies is

$$
p(x,y,z)=\frac{K(x,y)\Omega(y)K(x,z)\Omega(z)}{\lambda^2}.
$$

The two conditional transition rows given $x$ each have a denominator $\Omega(x)$. Those factors cancel the ground density at $x$. The endpoint vacuum factors remain. Integrating out one neighbor gives the stationary pair. Integrating out both gives $\Omega(x)^2$.

Let $G$ represent $Tv$. Such a continuous profile exists because a Wilson step smooths and the vacuum is positive. The best one-step prediction gives the identity

$$
\int p(x,y,z)|F(x)-G(y)|^2\,d\nu^3=\|v\|^2-\|Tv\|^2.
$$

To see it, expand the square. Both one-slice terms use the vacuum probability. The cross term is $\operatorname{Re}\langle v,T(Tv)\rangle=\|Tv\|^2$. The proof checks the physical subspace restriction and the same vacuum used by the stationary path law. [ThreeSlices](ThreeSlices.lean) · [PairPrediction](PairPrediction.lean) · [SpatialSum](SpatialSum.lean)

## 2. Turn one link

Let $h_j$ multiply just link $j$ on the left by $g_j\in\mathrm{SU}(2)$. It acts only on $x$. For the defining representation $\pi$ require

$$
\|(\pi(g_j)-I)u\|\le b\|u\|,\qquad b=1/\sqrt{3\beta}.
$$

The [Both Turns estimate](https://github.com/Grativy6/peer-review/tree/20bb5a0ba3303940e4a00c25e4ae704761177000/yang-mills/both-turns/PROOF.md) on the **raw kernel** charges $\exp(3\beta b^2)=\mathrm e$ for the opposite turns. It applies separately to the two wings. Write $X=(x,y,z)$ and $C=\mathrm e$. Then

$$
p(X)^2\le C^2p(h_jX)p(h_j^{-1}X).
$$

No estimate of an unknown vacuum ratio enters here. The spatial statistics below still use the vacuum probability. [ColumnTurn](ColumnTurn.lean)

Choose a real continuous mask $\phi_j(x)$ with $|\phi_j|\le1$. Define

$$
s_j(X)=\phi_j(x)-\frac{p(h_j^{-1}X)}{p(X)}\phi_j(h_j^{-1}x).
$$

Changing variables in the second term gives, for any continuous test $H$,

$$
\int p\,s_j H=\int p(X)\phi_j(x)\,[H(X)-H(h_j X)]\,d\nu^3.
$$

Use $H=F(x)-G(y)$. The prediction cancels, and the right side now needs only a single spatial slice,

$$
r_j(F)=\int \phi_j(x)[F(x)-F(h_jx)]\,d\rho(x).
$$

The statistic is **the squared magnitude of this mean**. Exchanging the square and the integral changes the test. Lean handles the real and imaginary parts separately.

For the cost, write $a=p(X),b'=p(h_j^{-1}X),c=p(h_j^{-2}X)$. Then $(b')^2\le C^2ac$, so

$$
a\,s_j^2\le a(1+b'/a)^2\le(1+C)(a+Cc).
$$

Haar invariance proves $\int p s_j^2\le(1+C)^2$. [Reweight](Reweight.lean) · [SpatialBank](SpatialBank.lean)

## 3. The mixed term vanishes exactly

If two distinct links share no elementary square, the Wilson action contains no term depending on both of them. The temporal comparison is a sum over individual links. Thus, with $j\ne l$ in the same admissible set,

$$
p(h_jh_lX)p(X)=p(h_jX)p(h_lX).
$$

This controls the density ratio in $s_l$. If $\phi_l(h_jx)=\phi_l(x)$ as well, then $s_l(h_jX)=s_l(X)$. The change-of-variables identity with $H=s_l$ gives $\int p s_j s_l=0$.

This is orthogonality of the scores. It makes no independence assumption about the interacting gauge field. The masks can depend on other colors and on their own link. They must be fixed functions satisfying the invariance rule. Setting a turn to the identity is allowed.

Bessel's inequality, applied separately to the real and imaginary prediction errors, gives

$$
\sum_{j\in A}|r_j(F)|^2\le(1+\mathrm e)^2
      \left(\|v\|^2-\|Tv\|^2\right)
$$

for a set $A$ meeting each elementary square at most once. The Lean proof expands one nonnegative square, so it needs no lower bound on the norm of each score. [NoSharedSquare](NoSharedSquare.lean) · [SumOfSquares](SumOfSquares.lean) · [Parallel](Parallel.lean)

## 4. Four classes cover the box

For the parity bits $a,b,c$ of a vertex on an even torus use the following colors for its three outgoing links. The two color coordinates are bits, with addition modulo two.

| Direction | Color |
|---|---|
| 0 | $(b,b+c)$ |
| 1 | $(a+c,1+a)$ |
| 2 | $(1+b,a)$ |

Reduction from $\mathbb Z/N$ to $\mathbb Z/2$ respects addition when $N$ is even. Therefore the eight vertex parities and three square orientations cover the general case, including seam crossings. Each face uses all four colors. The no-shared-square rule requires at least four because a face has four distinct links at side at least two. The formalization checks the four-color construction. The minimality argument is the elementary counting observation.

Summing the four estimates proves

$$
S(v):=\sum_{j\text{ all links}} |r_j(F)|^2
\le 4(1+\mathrm e)^2(\|v\|^2-\|Tv\|^2).
$$

This is the response of a grid of separate one-link turns, each evaluated from the same unperturbed distribution. No joint all-link displacement appears in the definition. [FourColors](FourColors.lean) · [WholeSlice](WholeSlice.lean)

## 5. Why the mask restriction matters

For independent fair signs $X_i$ and $F=\sum a_i X_i$, flipping $X_i$ with mask $X_i$ gives $r_i=2a_i$. Thus $\sum r_i^2=4\mathbb E F^2$. At constant density $C=1$ the abstract score cost is exactly four. The sum is attained with a zero predictor. With equal normalized coefficients each squared response is $4/n$.

Now take $F=\prod X_i$ and use $F$ for every mask. Every flip gives $r_i=2$, so the sum becomes $4n$ despite unit second moment. Every other active flip changes the mask. [ManySwitches](ManySwitches.lean) proves the general calculation and violation for $n>1$.

These controls establish sharpness in the independent-sign model only. Conditioning, the Wilson rotation price, and the use of four separate classes may introduce slack in the lattice estimate.
