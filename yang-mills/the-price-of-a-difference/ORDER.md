# Who stays ahead?

[Back to the mass question](README.md) · [Experiment](https://grativy6.github.io/peer-review/yang-mills/the-price-of-a-difference/explore.html#steps) · [Proof scope](MAP.md)

Take two independent copies of a stationary system. Give both the same real scoring rule. The chance that the first is strictly ahead is at most half. If we remember who led and by how much, can we detect every slow direction?

## An exact Wilson comparison

Use the [chosen signals](https://github.com/Grativy6/peer-review/tree/5d9460b10f67be3fe848e0f3b538a772537f622b/yang-mills/standing-room) from review 21. In ground-state coordinates let $f,g$ be the values of the chosen amplitude on neighboring slices of one path. The old one-step movement is $J=\|f-g\|_{L^2}^2$. Two independent paths give four numbers $a,b,c,d$ in time order on the first and second path respectively.

For one real component let

$$
L(s,t)=(s_+-t_+)^2+((-s)_+-(-t)_+)^2,
\qquad
B(a,b,c,d)=\frac{L(a-c,b-d)+L(a-d,b-c)}4.
$$

The first sum follows the two possible leaders. The second comparison reverses the second path's orientation. Both orientations are explicitly included in the statistic. On a reversible pair their expectations agree. For complex signals add the real and imaginary bills.

A change of sign gives $s^2+t^2$ in place of $(s-t)^2$. With no crossing, the two costs agree. Consequently

$$
\frac{(s-t)^2}{2}\le L(s,t)\le(s-t)^2.
$$

The two orientations produce the difference and sum of the two one-step changes. By the parallelogram identity their squares sum to twice the sum of squares. Taking the product expectation gives

$$
J/2\le\mathbb E B\le J.
$$

The pointwise factors are sharp. No mean-zero assumption enters this inequality. [Twice.lean](Twice.lean) integrates it for complex $L^2$ data. [WilsonLead.lean](WilsonLead.lean) instantiates it on the actual two-copy SU(2) Wilson path measure.

Under the same unit vacuum, total centered continuum tests, nonnegative self-adjoint generator and positive-time matching hypotheses as [AnyRound.lean](https://github.com/Grativy6/peer-review/blob/5d9460b10f67be3fe848e0f3b538a772537f622b/yang-mills/standing-room/AnyRound.lean#L33-L52), a positive continuum spectral gap in the specified sector is equivalent to

$$
\exists t>0,\ \forall n,\ \text{eventually at sites }i,\quad
0<t\,a_i\|Y_{i,n}\|^2\le \mathbb E B_{i,n}.
$$

This is **lead_iff_gap**. One number precedes every round. At each round the depth becomes large, with volume sufficiently large depending on depth. The same selected vector is used in both copies. This preserves the original limit order and the need for matching. It gives no interchange with a different construction. Neither the one-step criterion nor its proof uses the path survival theorem below.

## Why a slow direction makes a conspicuous competitor

Here and below work by hand with a stationary reversible Markov operator $T$ that is also positive semidefinite on $L^2(\mu)$. The time step has fixed physical duration $\tau>0$. One example is a suitable power of the normalized Wilson transfer in ground-state coordinates, on gauge-invariant functions with the physical sector specified. The following argument concerns an actual Markov realization.

For a real test $F$ of nonzero variance $V$, let $G(x,y)=(F(x)-F(y))_+$, $A=\{G>0\}$ and $P=T\otimes T$. For clarity, $P$ here denotes the two-copy step. The one-copy connected return at step $j$ is $r_j=\langle F-\mu F,T^j(F-\mu F)\rangle/V$.

- By symmetry $\mu^2(A)\le1/2$ and $\|G\|^2=V$. A measurement of membership in $A$ in the normalized squared-amplitude law of $G$ gives probability one. In the vacuum law it gives at most one half. The normalized squared overlap with the constant vacuum is at most $1/2$ by Cauchy–Schwarz.
- Write $G'$ for the lead with the copies reversed. By subtraction and exchange symmetry, $\langle G,PG\rangle-\langle G,PG'\rangle=Vr_1$. The cross term is nonnegative, so the normalized one-step loss of $G$ is at most $1-r_1$.
- Thus a real direction with return close to one yields a two-copy state visibly separated from vacuum with small **transfer loss**. Exact centering is unnecessary for the difference, but $V$ in this argument is the centered norm squared. A complex test separates into two real components when the transfer preserves that real structure. At least one component of positive variance has loss per variance at most that of the whole centered signal.

A large transfer return alone need not give small mean Hamiltonian energy. High-energy tails can spoil that inference. For a positive spectral floor $m$, every two-copy nonvacuum state has transfer factor at most $\exp(-m\tau)$ when the one-copy invariant sector has a unique vacuum and step $T=\exp(-\tau H)$. Hence every normalized lead has loss at least $(1-e^{-m\tau})/2$. If the full sector has arbitrarily slow centered real states, no such common lower bound is possible. This full-sector statement is separate from the supplied family of matched winners.

## Three observations

Let $G_j$ be the lead on the two paths at step $j$. Use the weighted record

$$
W=\frac{\mathbb E[G_0\,\mathbf 1_{\{G_1>0\}}\,G_2]}{V}.
$$

Then

$$
\boxed{\quad r_1^2\ \le W\ \le (1+r_2)/2.\quad}
$$

For the lower bound, condition on the middle pair. Reversibility and the Markov property give $VW=\|\mathbf1_A PG\|^2$. Since $G$ is supported on $A$, Cauchy–Schwarz bounds this below by $\langle G,PG\rangle^2/V$. Use the preceding comparison and $r_1\ge0$.

For the upper bound, forget the middle requirement. Write $D=F(x)-F(y)$. By swap symmetry the odd and even functions $D$ and $|D|$ have no mixed pairing at either lag. Since $2G=|D|+D$,

$$
4\,\mathbb E[G_0G_2]=\langle |D|,P^2|D|\rangle+\langle D,P^2 D\rangle
\le 2V+2Vr_2.
$$

The arithmetic implication is in [Three.lean](Three.lean) and [Three.v](Three.v). The path identities and spectral interpretation are pencil arguments. A single observed triple does not estimate the expectation.

**What this means for a whole sector.** For the stated full real sector put $\lambda=\|T|_{\mathbf1^\perp}\|$, with real span dense after complexification. Taking the supremum over all real tests gives $\lambda^2\le\sup_F W\le(1+\lambda^2)/2$. These bounds require only Rayleigh quotients approximating the norm, without an eigenvector at the edge. A uniform cap $\sup W\le q<1$ would imply a gap of at least $-\log(q)/(2\tau)$ when $0<q<1$. A gap of $m$ implies $\sup W\le(1+e^{-2m\tau})/2$. A fixed number of lattice ticks of vanishing physical duration would change the question.

## Does the order ever have to break?

For $k$ steps let $K=\mathbf1_A P\mathbf1_A$ and $u_k=\langle G,K^kG\rangle$. This charges the endpoint leads and requires strict leadership at every sampled step between them. For $c=r_1$,

$$
u_{j+2}-2cu_{j+1}+c^2u_j=\langle (K-c)G,K^j(K-c)G\rangle\ge0 .
$$

Here $K$ is a positive self-adjoint contraction. With $u_1\ge c u_0$, induction gives $u_k\ge Vc^k$. The algebraic propagation is checked in [Stay.lean](Stay.lean) and [Stay.v](Stay.v).

Even the unweighted event has a useful asymptotic comparison. Let $p_F(k)$ be its probability under stationary starts, including step zero. For bounded $F$, $u_k\le4\|F\|_\infty^2 p_F(k)$. Bounded real tests can approximate the supremum defining $\lambda$ by truncation. Conversely, for any unit vector supported on $A$, its squared constant component is at most $1/2$. The top centered factor for $P$ is $\lambda$, by the constant/centered tensor decomposition. Thus $\|K\|\le(1+\lambda)/2$ and $p_F(k)\le\mu^2(A)((1+\lambda)/2)^k$. Together,

$$
\lambda\le\sup_{F\ \mathrm{bounded}}\limsup_{k\to\infty}p_F(k)^{1/k}\le(1+\lambda)/2 .
$$

This uses fixed-time stationary dynamics with repeated sampling. The strict-order set can depend on the test. A single selected observable can miss slow motion. There is no identification of this supremum with a finite roster, real-time particle decay, or a Monte Carlo mixing time.

## Unresolved

We have an equivalent question and an obstruction. What feature of the physical Wilson measure forces enough crossing or loss of lead size in the required directions at a common physical time? Mere exchangeability gives the half bound on the initial set. It cannot force the paths to leave it.
