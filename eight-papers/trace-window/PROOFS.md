# The uniform estimate and a smaller test

[Overview](README.md) · [Experiments](https://grativy6.github.io/peer-review/eight-papers/trace-window/explore.html) · [Evidence](VERIFY.md)

## What Proposition 1.4 says

Fix the representation, conjugation-invariant matrix coefficient $c$, coefficient field $E$, excluded primes, embedding $*$ and compact support interval $I$ as in [Proposition 1.4](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/The-Birch-and-Swinnerton-Dyer-conjecture-for-abelian-varieties-over-number-fields-December-25-2026/build/main.tex#L780-L805). The translate space excludes all nonnegative integral powers of the cyclotomic character. The good-prime values are integral with polynomial growth at every archimedean place. For each $\varepsilon>0$ the claim is a single $K$ and constant such that

$$
|\mathcal L_X(\psi)|\ \ll\ X^{\alpha_* -1/2+\varepsilon}
  \max_{0\le i\le K}\|\psi^{(i)}\|_\infty,\qquad
\mathcal L_X(\psi)=\sum_{p\notin S}\frac{\log p}{p}\,\iota_*(c_p)\psi(\log(p/X)).
$$

This concerns all $X\ge2$ and all smooth tests supported in $I$. In particular the test can depend on $X$. The constant can depend on the fixed arithmetic data, support and allowance. Throughout, “uniform” has precisely this meaning. We use $K$ for the derivative order and $K_{\rm mesh}$ for the mesh exponent, which the paper also calls $K$.

### The application really needs moving tests

In [the logarithm calculation](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/The-Birch-and-Swinnerton-Dyer-conjecture-for-abelian-varieties-over-number-fields-December-25-2026/build/main.tex#L372-L392) take a smooth compactly supported partition window $w$, $X=\exp M$ and $\psi_{M,s}(t)=w(t)e^{(1-s)t}/(M+t)$. For fixed $K$, Leibniz’s rule gives $O(1/M)$ for the indicated norm uniformly on a compact set of $s$. The window support is fixed. For $\alpha_*=1/2$, a compact set with $\Re s\ge1+\delta_0$ and $0<\varepsilon<\delta_0$ gives a majorant $M^{-1}\exp(-(\delta_0-\varepsilon)M)$ up to a constant. The margin disappears at the boundary. The central value uses further arguments.

### Check of the printed reduction

Let $r$ be translation rank, $d_j$ the real local degrees, $A=\sum d_j\alpha_j$, $\kappa=A\eta+[E:\mathbb Q]\theta$, and $d=X^{-\eta}$. The [parameter order](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/The-Birch-and-Swinnerton-Dyer-conjecture-for-abelian-varieties-over-number-fields-December-25-2026/build/main.tex#L2332-L2379) works. Choose $0<\sigma<\min(1,d_*\varepsilon/2)$, then $\eta,\theta>0$ small enough that

$$
r\kappa<\sigma,\qquad \eta/2+\sigma/d_*<\varepsilon,
$$

and finally $k\eta>3$. The zero coefficient is trivial. For complex tests at a real place one takes real and imaginary parts separately, absorbing a constant. Choosing a larger compact interval $I^+$ leaves a fixed margin for translations.

If a uniform estimate fails, normalization gives a sequence of unit-norm tests with responses at least $X^{\alpha_*-1/2+\varepsilon}$ and $X\to\infty$. Bounded $X$ cannot cause divergence because only finitely many primes enter. In the response to $-\log(1+dW)$, differentiating $k$ times in $W$ costs $O_k(d^k)$ on $|W|\le1$, since $1+dW\ge1/2$ eventually. Total absolute coefficient mass is $O(X^{\alpha_*})$ on a fixed log interval. Indeed $\sum_{p\le Y}\log p=O(Y)$ follows by bounding the product for $N<p\le2N$ by the central binomial coefficient and summing dyadic intervals.

Normalize the Taylor polynomial by its largest coefficient in magnitude and put its phase in the sink test. That coefficient dominates the original value. Replacing row $i$ of the identity by a bounded row with diagonal entry one gives a bounded inverse because the change from the identity squares to zero. This remains true when the maximizing index changes along the sequence. The [sampling calculation](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/The-Birch-and-Swinnerton-Dyer-conjecture-for-abelian-varieties-over-number-fields-December-25-2026/build/main.tex#L2279-L2312) uses the unit total Frobenius-class mass. Each source translation stays in the larger interval on the support of any contributing test. The two relative errors are bounded by constants times

$$
X^{2-K_{\rm mesh}-\varepsilon},\qquad X^{1/2-k\eta-\varepsilon}.
$$

Both are $o(X^{-2})$. In particular they meet [Definition 4.4](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/The-Birch-and-Swinnerton-Dyer-conjecture-for-abelian-varieties-over-number-fields-December-25-2026/build/main.tex#L2210-L2231) since $Q\asymp X^\sigma$, $\sigma<1$. [Lemma 4.5](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/The-Birch-and-Swinnerton-Dyer-conjecture-for-abelian-varieties-over-number-fields-December-25-2026/build/main.tex#L2233-L2256) with only that row active gives, for its response size $S$,

$$
 S\ll (\log X)^4 X^{\alpha_*-1/2+\eta/2+\sigma/d_*}.
$$

The strict exponent gap absorbs the fourth power of the logarithm. Thus the printed reduction passes **conditional on Lemma 4.5**. It does not require the later multi-response Fourier argument.

## A one-row variation

We now specialize to real tests and rational coefficients, $\alpha_*=A=1/2$, $1\le r\le4$. This covers the numerical parameters of a two-dimensional weight-one trace over $\mathbb Q$ because [the rank is bounded by the square of the dimension](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/The-Birch-and-Swinnerton-Dyer-conjecture-for-abelian-varieties-over-number-fields-December-25-2026/build/main.tex#L863-L892). We retain the other hypotheses of the proposition. The phrase “one row” means $\nu=1$, one full word, pivot always in position zero. The paper’s proof already has only one **active** row, whose position may vary.

Use $m\ge2$ for the first omitted Taylor order and graph parameter $k=m-1$. There are $u=m$ appended entries and $N=r+m$ source sides. Put $K=J+m$ and normalize all derivatives of the smooth test through $K$ to have sup norm at most one.

### Pick the derivative before fitting the polynomial

Write $F(a)=\mathcal L_X(\psi(\cdot+a))$, taking the finite sum over the enlarged window. Then $F^{(j)}(a)=\mathcal L_X(\psi^{(j)}(\cdot+a))$ for the shifts used below. The same coefficient bound gives $|F^{(j)}(a)|\le C\sqrt X$ for $j\le K$. Suppose $|F(0)|\ge X^\varepsilon$. Choose $0<\delta<\eta$, $B=X^\delta$ and require

$$
 1/2 < \varepsilon+\delta(J+1).
$$

Maximize $B^{-j}|F^{(j)}(a)|$ over $0\le j\le J+m$ and $|a|\le2jd$. Each search is compact. The value at $(0,0)$ rules out every $j>J$ for sufficiently large $X$. At a maximizing pair write $g=F^{(j)}$, $S=|g(a)|$. For $1\le i\le m$ and $|t|\le2d$ we have

$$
 S\ge B^j|F(0)|,\qquad |g^{(i)}(a+t)|\le S B^i.
$$

Indeed $|a+t|\le2(j+i)d$. The wider intervals are important. Maximizing all derivatives on one closed interval would leave a boundary problem.

Use $\operatorname{sgn}(g(a))\psi^{(j)}(\cdot+a)$ as the new test. Its size and first derivative are bounded by one and its support fits inside the original fixed margin for large $X$, because $2(J+1)d\to0$. This is a legal choice even when the maximizing pair varies with the input. [Select.lean](Select.lean) verifies the selection inequality and [Window.lean](Window.lean) the finite-sum differentiation.

### One constant pivot

Taylor expand $g(a-\log(1+dW))/g(a)$ at $W=0$. The constant coefficient is one. On $|W|\le1$ each derivative of positive order $i\le m$ is $O_m((Bd)^i)$ by the preceding bound, the chain rule and $B\ge1$. Thus the degree-$m-1$ coefficients are uniformly bounded and the error is $O_m((Bd)^m)$. This time the normalized polynomial itself is row zero and all other entries of the polynomial vector are the usual monomials.

For $m=3$ put $z=dW$. The quadratic is

$$
 1-\frac{g'(a)}{g(a)}z+
   \frac{g'(a)+g''(a)}{2g(a)}z^2 .
$$

For $d\le1/2$, $Bd\le1$, the coefficients in $W$ have modulus at most one and the error is at most $7(Bd)^3$. For $t=-\log(1+z)$ use $|t|\le2d$, $|t+z|\le2d^2$, $|t+z-z^2/2|\le2d^3$ and $|t^2-z^2|\le6d^3$. The third-order Taylor term costs at most $8(Bd)^3/6$. These estimates, including the change of coordinate, are [proved together in Lean](Uniform.lean).

## Relaxing the endpoint

For clarity, this is a proposed modification of the **one full word over the rationals** argument. We have not changed the statement of the printed lemma. Write $Q=q^{b_0}\asymp X^\sigma$. In [the final transport step](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/The-Birch-and-Swinnerton-Dyer-conjecture-for-abelian-varieties-over-number-fields-December-25-2026/build/main.tex#L5542-L5589) take $e_0=b_0$, $D_0=1$, and $w_*=|\Pi_D|/X^\sigma$. If the normalized sampled response differs from $P_0(W_y)$ by $\Delta_y$, then

$$
 \frac{|V_y-\Pi_D P_0(W_y)|}{w_*}= X^\sigma|\Delta_y|.
$$

The [endpoint hypothesis in Lemma 8.6](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/The-Birch-and-Swinnerton-Dyer-conjecture-for-abelian-varieties-over-number-fields-December-25-2026/build/main.tex#L5332-L5367) asks for $O(1)$, with no need for this quantity to converge to zero. Thus $\sup_y|\Delta_y|=O(Q^{-1})$ works. Averaging the additional phase shifts costs $O(X^{-6})$ in these units by [Lemma 8.9](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/The-Birch-and-Swinnerton-Dyer-conjecture-for-abelian-varieties-over-number-fields-December-25-2026/build/main.tex#L5503-L5539). The velocity bound is set by $S$ and the sink coefficient bound, independently of this approximation error.

We traced all references to the response display through the end of the allocation proof. The near gap uses the exact polynomial and its bounded inverse. The sampled responses enter the endpoint comparison above. The exact local periodicity comes from the congruence, not from approximating the polynomial. The other estimates, including the cost of differentiating and the comparison of energies, are unchanged conditional on the paper’s graph claims.

### A rounding test

Hold $y=x-m\bmod Q$ fixed, with $m$ uniform on $0,\ldots,Q-1$ and $x$ determined by $y,m$. Replacing the slope 1 by $1+1/D$ changes this reading by $-\lfloor m/D\rfloor$ modulo $Q$. If $D$ divides $Q$ there are precisely $Q/D$ equiprobable differences. For $Q=256,D=16$ this is four bits. For $D=Q$ the aligned change is zero. With an arbitrary starting offset a slope perturbation of size at most $1/Q$ changes a floor by at most one.

Consequently on $Q=2^b$ words an error $2^{-j}$ can cost exactly $b-j$ extra bits. For $j$ a fixed fraction of $b$ below one, that cost is linear in $b$. This tests the small-conditional-entropy argument. It does not imply that a large conditional entropy forces an energy change for a given graph. [Endpoint.lean](Endpoint.lean) proves the rounding and block counts.

## Exact parameter frontier

Use $\rho=2$ to retain the printed tolerance or $\rho=1$ for the preceding variation. Here $\rho$ is just a scalar parameter. In the worst-case rational calculation $r=4,A=1/2$ the conditions are

$$
0<\delta<\eta<1,\quad 0<\sigma<1,\quad \theta>0,\quad
2\eta+4\theta<\sigma,\quad \eta/2+\sigma<\varepsilon,
$$
$$
 \rho\sigma\le m(\eta-\delta),\qquad 1/2<\varepsilon+\delta(J+1).
$$

The relative sampling error is $O(X^{2-K_{\rm mesh}-\varepsilon})$ for the selected normalized test when $S\ge X^\varepsilon$. It is absorbed in either tolerance. In fact the weaker $S\ge1$ suffices since $K_{\rm mesh}=8+1/2$. For $0<\varepsilon<1/2$, $m\ge2$ an integer, and $J\ge0$, these conditions are feasible exactly when

$$
 m>2\rho,\qquad 5m(1/2-\varepsilon)<2\varepsilon(m-2\rho)(J+1).
$$

Necessity follows from $\eta<2\varepsilon/5$ and $m\delta<(m-2\rho)\eta$. Conversely choose successive interior points in the open intervals

$$
\frac{1/2-\varepsilon}{J+1}<\delta<
\frac{2\varepsilon(m-2\rho)}{5m},\qquad
\frac{m\delta}{m-2\rho}<\eta<\frac{2\varepsilon}{5},
$$
$$
2\eta<\sigma<\min\{\varepsilon-\eta/2,m(\eta-\delta)/\rho\}.
$$

Take $\theta=(\sigma-2\eta)/8$. Thus the least derivative order for **these inequalities** and fixed $m,\rho$ is

$$
 K=m+\left\lfloor\frac{5m(1/2-\varepsilon)}{2\varepsilon(m-2\rho)}\right\rfloor .
$$

The strict inequality explains the floor, including when the fraction is integral. With $\varepsilon=1/100$, the quadratic uses $m=3$, $\rho=1$, $J=367$. The quartic uses $m=5$, $\rho=2$, $J=612$. [Budget.lean](Budget.lean) proves feasibility and both minima. The small numerical exponents can give very slow asymptotic convergence. There is no numerical estimate here of the first usable $X$.

In the original parameter prescription, $\eta<2\varepsilon/5$ forces $k>15/(2\varepsilon)$ if $k\eta>3$. Any integer strictly above this threshold allows such an $\eta$ and then choices of $\sigma,\theta$. At $0.01$ the minimum is 751. The prescription is sufficient, with no assertion in the paper that it is optimal.

### Why not a line?

Consider a smooth local response $F(t)=e^t$ on the search region. It can arise for the abstract finite-sum test model by multiplying an exponential by a compact cutoff equal to one on the relevant interval and using one sample. Multiplying by a scalar, translating or choosing a derivative leaves the normalized shape

$$
 f_d(W)=\frac{1}{1+dW}.
$$

This is a control on uniform approximation, with no proposed realization by a large Frobenius sum. At $-1,0,1$ the second difference is $2d^2/(1-d^2)$. Every affine function has zero second difference. A uniform affine error $E$ therefore satisfies $E\ge d^2/[2(1-d^2)]$. If the constant coefficient is fixed to one the central error is zero and the bound doubles. It is attained by $1-dW/(1-d^2)$, as [Barrier.lean](Barrier.lean) verifies.

For $d=X^{-\eta}$ and $\sigma>2\eta$, this cannot be $O(X^{-\sigma})$. The quadratic $1-dW+d^2 W^2$ has uniform error at most $2d^3$ when $d\le1/2$. The obstruction concerns approximation over the full interval. It is not a lower bound on every possible choice of test or proof of Proposition 1.4.

## Where verification stops

The following is the dependency path we checked. The statements in the right column remain hypotheses of the smaller proof to the extent indicated.

| Dependency | Local check and surviving obligation |
| --- | --- |
| [Translation table and lattice](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/The-Birch-and-Swinnerton-Dyer-conjecture-for-abelian-varieties-over-number-fields-December-25-2026/build/main.tex#L1951-L2002) | Evaluation at a basis of dual coordinates puts the integral row span inside a finite free module over a discrete valuation ring. Inverting the label and using centrality converts a column relation into a translate relation. Interpolating the distinct eigenvalues $1,p,\ldots,p^k$ then contradicts exclusion. For the quadratic, this particular step only uses powers through two. We retain the original hypotheses. |
| [Mixing and contact](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/The-Birch-and-Swinnerton-Dyer-conjecture-for-abelian-varieties-over-number-fields-December-25-2026/build/main.tex#L2701-L2949) | The one-color spectral estimate matches [Paper 2, Corollary 5.5](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/Synthetic-arithmetic-cohomology-I-Construction-and-Riemann-Roch-December-25-2026/build/main.tex#L1959-L1968). In a contact the factors $e^t$ and $e^{-(t+\log p)}$ give $1/p$. The mass sum over the Frobenius class is one. This uses the off-diagonal formula and actual contact identification in [Paper 2, Theorem 32.3](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/Synthetic-arithmetic-cohomology-I-Construction-and-Riemann-Roch-December-25-2026/build/main.tex#L19724-L19740). We checked the substitutions, not the construction of these objects. |
| [Erasure and layers](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/The-Birch-and-Swinnerton-Dyer-conjecture-for-abelian-varieties-over-number-fields-December-25-2026/build/main.tex#L2972-L2997) | The hard requirement is rank after *any* selection of edges. The layer estimate below explains why bounding one edge at a time would be inadequate. We still require [the common realization](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/The-Birch-and-Swinnerton-Dyer-conjecture-for-abelian-varieties-over-number-fields-December-25-2026/build/main.tex#L2602-L2631) and exactness of its maps. |
| [Flags, copying, common prefixes](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/The-Birch-and-Swinnerton-Dyer-conjecture-for-abelian-varieties-over-number-fields-December-25-2026/build/main.tex#L4119-L4154) | A bounded carry gives bounded conditional entropy. Prefix partitions at block boundaries suffice for the upper energy bound in [Lemma 6.15](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/The-Birch-and-Swinnerton-Dyer-conjecture-for-abelian-varieties-over-number-fields-December-25-2026/build/main.tex#L4257-L4276). Its proof uses a common sum of prefix flags and the superadditive integral. We do not assume all observations have simultaneous independent coordinates. The Gaussian realization and rank-preserving passage to limits remain external. |
| [Near energy gap](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/The-Birch-and-Swinnerton-Dyer-conjecture-for-abelian-varieties-over-number-fields-December-25-2026/build/main.tex#L4630-L4640) | With one whole word the digit surplus is $\gamma=\sigma-r\kappa>0$. The initial free count is $F_0=rb'+ub_0-b_0$. Hence $F_0/b_0\to N-\gamma/\sigma$. Subtracting the final disjoint-omission bound gives a limiting lower bound $\sigma(1/(N-\gamma/\sigma)-1/N)>0$ after removing clipping. This requires the auxiliary pairings and the shears in §7. |
| [Far marginals](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/The-Birch-and-Swinnerton-Dyer-conjecture-for-abelian-varieties-over-number-fields-December-25-2026/build/main.tex#L5111-L5217) | The two sink sides supply a total budget. Sorting by marginal per weight lets the cheapest half test a deficit. A fractional edge costs at most one edge error. The rank assertion must be uniform even when the chosen subset depends on the marginals. |
| [Far derivative and averaging](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/The-Birch-and-Swinnerton-Dyer-conjecture-for-abelian-varieties-over-number-fields-December-25-2026/build/main.tex#L5393-L5540) | One common threshold makes the source order agree with the induced local orders. Vanishing activation at cell boundaries permits the discrete jump. The grid rows and phases yield a period at each sink. Their derivatives integrate to zero over the corresponding phase. The remaining bound is conditional on the rank, stability and score estimates. |

### The erasure bottleneck

At a single source, a partition into height shares $h_i$ with sum one incurs a residual at most $\mu(P)D_y\sum h_i^2$. The crucial order of limits in [lines 3167–3197](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/The-Birch-and-Swinnerton-Dyer-conjecture-for-abelian-varieties-over-number-fields-December-25-2026/build/main.tex#L3167-L3197) is to **fix the graph first**. Then $D_y$ is finite and the sum of squares is at most the mesh. Sending the mesh to zero is legitimate if the other charge stays uniform.

[Lemma 5.11](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/The-Birch-and-Swinnerton-Dyer-conjecture-for-abelian-varieties-over-number-fields-December-25-2026/build/main.tex#L3209-L3294) builds a single null plateau before varying the level. On a wider tape, the comparison onto a layer uses
$\max(sP^\flat,tP)=sP^\flat+(t-s)P$, since the plateau agrees with the profile on its support. The ranks telescope and the degrees charge the spectral energy only once. The contact choice allows a prior overlapping the source increment, as [Paper 2, Theorem 32.17](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/Synthetic-arithmetic-cohomology-I-Construction-and-Riemann-Roch-December-25-2026/build/main.tex#L21437-L21452) requires. The remaining verification task is to realize all the relevant restrictions, shifts, layer quotients and near/far maps in the same system. We did not reconstruct that system.

### What the final client assumes

For fixed clipping height $h$, a far cost $C(t)$ and first moment $\mu$ on a domain of length one, substitution in the [energy definition](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/The-Birch-and-Swinnerton-Dyer-conjecture-for-abelian-varieties-over-number-fields-December-25-2026/build/main.tex#L3499-L3510) gives

$$
 E(C,\mu)=3h^2-2h\mu-2\int_{-h}^h C(t)\,dt .
$$

Choose $h$ sufficiently large first. The near gap and [comparison of readings](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/The-Birch-and-Swinnerton-Dyer-conjecture-for-abelian-varieties-over-number-fields-December-25-2026/build/main.tex#L4236-L4245) must give a positive far gap $G$ for all sufficiently large $X$. Let each deterministic endpoint cost differ from the averaged one by at most $e_0$. Suppose the path derivative is bounded by $L/S$ and $2h|\mu_1-\mu_0|+8h e_0\le G/2$. The mean-value theorem bounds the cost difference by $2e_0+L/S$. Integrating yields $G\le G/2+4hL/S$, hence $S\le8hL/G$.

[Bridge.lean](Bridge.lean) proves this implication. Here $L$ is a constant times $(\log X)^4 X^{\eta/2+\sigma}$, using the [velocity estimate](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/The-Birch-and-Swinnerton-Dyer-conjecture-for-abelian-varieties-over-number-fields-December-25-2026/build/main.tex#L5564-L5578) for $\alpha_*=1/2$. The larger power lower bound $X^\varepsilon$ contradicts it. The graph estimates must be uniform for the selected tests; a failure of uniformity would give a sequence of allowed data, to which the paper's sequential limits apply with $h$ fixed.

[Window.lean](Window.lean) states the real finite-sum theorem at $0.01$ with `GraphInput` still in its hypotheses. In the arithmetic specialization use the prime weights, translated log positions and the coefficient-mass estimate above. The code proves the implication from these data. It does not construct §5’s diagram or verify the arithmetic theorem unconditionally.
