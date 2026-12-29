# A positive route using one stationary move

[Overview](README.md) · [Counterexample](WINDING.md) · [Proof boundaries](VERIFY.md)

## What to measure

At cutoff $i$ let $T_i$ be the physical step of duration $a_i$, and let $z_i$ represent a fixed centered continuum test. Evolve it for $k_i=\lceil1/a_i\rceil$ steps, giving $f_i=T_i^{k_i}z_i$. Use ground-state coordinates in the pair law $Q_i$. Observe the function $F_i(X,Y)=f_i(X)$ of **one** endpoint.

Make two realizations of the stationary pair by a controlled move. We need two constants $d,\tau>0$ independent of the test and cutoff. Let $s$ be the move duration. The test is

$$
a_i\beta_i s^2\le\tau,\qquad
\mathbb E|f_i(X')-f_i(X)|^2\ge d^2\,\mathbb E|f_i(X)|^2 .\tag{1}
$$

Stationarity alone is insufficient. The move must have the velocity control in §3. In particular two fresh independent samples have no automatic cost certificate. Both realizations must come from the specified law. This is an auxiliary update clock, distinct from physical Euclidean time.

**Consequence.** For any $M>\tau/d^2$, every sufficiently fine successful cutoff on a live matched test admits the [original pair certificate](https://github.com/Grativy6/peer-review/blob/410c4cce6ef94223198782a8e3854186979e3e97/yang-mills/the-other-triangle/Scale.lean) with $a_i(1+\beta_i C)<M$. The cutoff threshold may depend on the test. Success on arbitrarily fine cutoffs for each live member of a dense test family would suffice for every $0<m<d^2/\tau$ in the continuum comparison. For an eventual bound on the entire tail, require eventual success there.

This is a sufficient reduction. The lower motion estimate in (1) for genuine weak-coupling insertions is still open.

## 1. Why the two-endpoint function resembles a single signal

Suppress the index. Use the [Gaussian bridge](https://github.com/Grativy6/peer-review/blob/410c4cce6ef94223198782a8e3854186979e3e97/yang-mills/the-other-triangle/PROOF.md) with $N=\|F\|^2$ and $r=\mathrm{Re}\langle f,Tf\rangle>0$. Here $N$ is the variance, unrelated to the side count used in the winding proof. Write $H=H_f$ for the averaged normalized pair function, $A_t$ for the posterior second moment and $G_t$ for the symmetrized measurement before normalization. Let $g_t=G_t/(A_t+r)$. Exchangeability and the two endpoint identities give $\langle F,g_t\rangle=1/2$. Conditional Jensen and averaging imply

$$
\|g_t\|^2\le\frac{A_t}{(A_t+r)^2}\le\frac1{4r}.
$$

The second inequality is just $(A_t-r)^2\ge0$. Integrating and applying Jensen again gives

$$
\langle F,H\rangle=1/2,\qquad
1\le4N\|H\|^2\le N/r,\qquad
\frac{\|F-2NH\|^2}{N}=4N\|H\|^2-1 .\tag{2}
$$

Thus, when $N\le(1+\epsilon^2)r$, the relative error in replacing $F$ by $2NH$ is at most $\epsilon$. This controls an $L^2$ difference. It would be invalid to conclude that their gradients are close. [Refresh](Refresh.lean) checks the Hilbert-space implication. [Flight.Record](Flight.lean) lists all analytic inputs, including the two per-time conditions above, without a Poincaré bound.

## 2. Why the relative error vanishes

Assume the original returns at $\lceil1/a_i\rceil$ and $\lceil2/a_i\rceil$ tend to finite numbers $u,w$ with $w>0$. No matching at time zero is needed. Take any $m$ so large that $u e^{-m}<w$. If $r_i\le e^{-ma_i}N_i$ on arbitrarily fine cutoffs, log convexity of the return sequence gives the second return at most the first times $e^{-m(1-a_i)}$ there. This contradicts convergence. Consequently $r_i>e^{-ma_i}N_i$ eventually. For every fixed $\epsilon>0$, $N_i\le(1+\epsilon^2)r_i$ eventually. This proves that $4N_i\operatorname{Var} H_{f_i}\to1$ for the centered pair functions. [Steady](Steady.lean) proves the needed relative inequality with the same ceiling convention as [Appendix U](https://arxiv.org/pdf/2612.30552v1#page=526).

## 3. A move that pays for its own cost

Let $B$ take a pair observable to its change across two identically distributed realizations. The two evaluation maps are isometries into a common $L^2$ space, so $\|Bv\|\le2\|v\|$. Suppose the path for $H$ satisfies

$$
BH=s\int_0^1 V_t\,dt,\qquad \|V_t\|\le \|\nabla H\|.
$$

Then $a\beta\|BH\|^2\le\tau\|\nabla H\|^2$. This is what the Lean structure [Flight](Flight.lean) asks for. It allows a larger stationary space containing momenta.

One mathematical realization is exact Hamiltonian flow for the stationary pair density $q$ relative to Riemannian volume, with Hamiltonian $-\log q + |p|^2/2$ and initial covectors standard Gaussian in orthonormal frames. We mean the physical pair's joint density, including its two vacuum factors. For the finite compact group take the canonical cotangent volume. The Hamiltonian vector field has zero divergence in canonical charts by cancellation of the mixed derivatives and conserves the Hamiltonian. The flow exists for all times because the base is compact, the potential is smooth and bounded and bounded-energy sets are compact. Its stationary measure is the product of $q$ with the indicated conditional Gaussian. At every time,

$$
\mathbb E|\langle p^\sharp,\nabla H\rangle|^2=\mathbb E_Q|\nabla H|^2 .
$$

This uses the conditional covariance in the gradient direction. Replacing it by the total expected squared momentum would insert the dimension of the box. The path integral follows for smooth functions by the chain rule. Extend by Sobolev approximation and the two isometries for endpoint evaluation and velocity, then use the integrated norm bound. An independent random flight length is also allowed with $s$ its root mean square and the velocity multiplied by length divided by $s$. No numerical integrator is presumed exact.

The preceding geometric realization is a hand argument. This is an analytic test of the pair law, not an assertion that sampling the vacuum is efficient. A trajectory that only updates $Y$ fails the movement test for $F=f(X)$ immediately.

## 4. Convert motion to a bound

By (2), if $\|BF\|\ge d\|F\|$ then

$$
(d-2\epsilon)\sqrt N\le 2N\|BH\|.
$$

For $2\epsilon<d$ this and the velocity budget give

$$
\|H\|^2\le
\underbrace{\frac{(1+\epsilon^2)\tau}
 {a\beta(d-2\epsilon)^2}}_{C}\,\|\nabla H\|^2 .
$$

[Refresh.upper](Refresh.lean) and [Refresh.price](Flight.lean) supply that constant to the earlier comparison. [Refresh.scale and Refresh.common](CostScale.lean) prove the scale and continuum assertions above. If $M>\tau/d^2$, first choose $\epsilon$ small enough to leave room below $M$, then take $a$ sufficiently small. There is no substitution of a static gap as an assumption.

[NoMotion](NoMotion.lean) runs the check backwards. If the necessary scaled price is at least $L$, then $N/r-1\le a/L$ at the heated vector. Once $a\le\epsilon^2 L$ and $L>(1+\epsilon^2)\tau/(d-2\epsilon)^2$, a flight with (1) is impossible. The winding example therefore warns against imposing a movement guarantee on every global signal.

## 5. A clock can miss real motion

For a scalar Gaussian pair with one-step correlation $q=e^{-ma}$ and coupling $\beta>0$, choose marginal variance $\sigma^2=q/[\beta(1-q^2)]$. Its sum coordinate has variance $C=\sigma^2(1+q)$. The [Gaussian equality case](https://github.com/Grativy6/peer-review/blob/410c4cce6ef94223198782a8e3854186979e3e97/yang-mills/the-other-triangle/SCOPE.md) gives

$$
1/m-a\ \le\ a\beta C=\frac{a}{e^{ma}-1}\ \le\ 1/m .
$$

[GaussianPrice](GaussianPrice.lean) proves these inequalities, equality-data existence and both limits. At fixed $m>0$ the price tends to $1/m$ for **any** positive coupling sequence. With $m=a\to0$ it diverges. Thus even the same $\beta(a)$ by itself cannot settle the issue in the abstract Gaussian class.

The two normalized Gaussian coordinates evolve as independent oscillators with frequencies $1/\sqrt C$ and $1/\sqrt{\sigma^2(1-q)}$. With $s^2=\tau/(a\beta)$ the squared movement divided by the first endpoint's variance is

$$
(1+q)(1-\cos(s/\sqrt C))+
(1-q)(1-\cos(s/\sqrt{\sigma^2(1-q)})).
$$

At fixed $m$ this tends to $2(1-\cos\sqrt{m\tau})$. A full turn gives zero even with a positive gap. A random duration uniform on $[0,\sqrt3s]$ replaces each cosine by $\operatorname{sinc}(\sqrt3\,\cdot)$, where $\operatorname{sinc}(x)=\sin(x)/x$ with value one at zero. Its limit is $2(1-\operatorname{sinc}\sqrt{3m\tau})$, strictly positive for $m,\tau>0$. Both limiting movement fractions divided by $\tau$ approach $m$ as $\tau\downarrow0$. The [experiment](https://grativy6.github.io/peer-review/yang-mills/six-routes/explore.html) and [numerical diagnostic](check.py) demonstrate the timing issue. The Gaussian formulas are controls and do not establish (1) on a Wilson law.
