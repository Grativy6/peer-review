# Summary

[Overview](README.md) · [Eight experiments](https://grativy6.github.io/peer-review/eight-papers/family/explore.html) · [Verification](VERIFY.md)

**Scope.** We checked selected steps in each of the eight December 25, 2026 manuscripts in OpenAI’s Family 387, at [revision 0364b3e](https://github.com/openai/math/tree/0364b3e06d1c3b91010358658966a9ae79491f15). The underlying claim identifies a central order and leading coefficient for abelian varieties over number fields. The argument brings together Artin zeros, synthetic cohomology, arithmetic volumes and a cancellation estimate for Frobenius traces. A final paper separates individual twists.

**Verdict.** The selected implications below survive with their stated inputs. Paper 8’s explicit modular-symbol data reproduce. We have no verified counterexample to the eight manuscripts. The full chain to the Birch and Swinnerton-Dyer formula is **not established by this review**.

We performed sequential self-review. All eight sources and published PDFs were inventoried. We checked referenced passages and dependencies selectively across 1,312 proof environments. The [coverage table](VERIFY.md) separates lexical checks, mathematical arguments, exact computation and Lean clients.

# Main mathematical concerns

These are open verification obligations. We have not demonstrated a fatal gap.

* **Uniformity before taking a limit.** [Paper 1, Proposition 3.4](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/Artin-holomorphy-and-positive-interpolation-December-25-2026/build/main.tex#L713-L735) needs a bound independent of the number of moving intervals. [Paper 7, Proposition 1.4](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/The-Birch-and-Swinnerton-Dyer-conjecture-for-abelian-varieties-over-number-fields-December-25-2026/build/main.tex#L780-L805) requires a derivative estimate uniform over tests with fixed support. The two uniformities have different sources. In each case checking a single input would fall short. We checked the uses described below. Neither underlying estimate has been independently derived here.
* **Constructing the comparison objects.** The true inputs to the volume argument include the simultaneous section construction, the comparison with Galois cohomology and the curvature theorem. The scalar deductions in this report cannot supply those objects. In particular [Paper 4, Proposition 86.4](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/Synthetic-arithmetic-cohomology-III-Periods-heights-and-regulators-December-25-2026/build/main.tex#L51364-L51421) and [Paper 5, Theorem 1.4](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/The-strong-Birch-and-Swinnerton-Dyer-conjecture-for-elliptic-curves-over-Q-December-25-2026/build/main.tex#L436-L452) carry assumptions used later.
* **Earlier finiteness input.** Papers 3–8 cite the separate finiteness manuscript. We checked the scale calculation touched by the December 25 correction. We did not verify that manuscript’s main theorem. See the [correction note](VERIFY.md#the-separate-correction).

# Other mathematical concerns

## 1 The cost of recurrence

[Proposition 5.2, p. 19 and its application](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/Artin-holomorphy-and-positive-interpolation-December-25-2026/build/main.tex#L1506-L1589). Fix an almost-periodic orbit, a continuous real quadratic form, and a separated-list bound with common constants. For each target vector, uniform trigonometric approximation gives returns with bounded gaps. For the finite approximation, the phase orbit has compact closure, covered by finitely many small balls centered at orbit points. Subtracting a center time produces an approximate period within a bounded distance of any prescribed time.

Take returns separated by at least $\Delta$ and at most $\Delta+L$. Monotonicity of $W$ makes the divergent integral of $1/W$ a lower test for divergence of the sum of the amplitudes $b_i$. Stop a group on first reaching $A c_j$. Its overshoot is at most two, and

$$
\sum_i W_i b_i^2\le 2\sum_i b_i \le 2\sum_j(Ac_j+2).
$$

The hypothesized lower bound divided by $A^2$ tends to zero. Taking return and perturbation errors at most $1/A$ gives convergence to the chosen finite cone combination after normalization. The potentially growing return gap affects the waiting time, not the cost cap. Continuity gives the closed cone. This step passes. [Lean checks the first inequality](Estimates.lean).

**Boundary test.** If the integral assumption is dropped, take $W(t)=t^2$, $b(t)=t^{-2}$, separation one, $Z=1$, $X_*=0$, no error and $q(x)=-x^2$. All selected amplitudes together total at most $\sum_{j\ge1}j^{-2}<2$. A common constant 4 works for every finite list although $q(1)<0$. This explains why the divergent weight in the actual argument matters.

**Transfer to Paper 2.** [Corollary 6.5](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/Artin-holomorphy-and-positive-interpolation-December-25-2026/build/main.tex#L1874-L1902) uses a label-independent change in a zero-frequency jet. Its matrix is a scalar times the invariant projection. This vanishes in a nontrivial irreducible, and the trivial representation has no zeta zero at the real midpoint. [Paper 2, Theorem 5.13](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/Synthetic-arithmetic-cohomology-I-Construction-and-Riemann-Roch-December-25-2026/build/main.tex#L2283-L2359) takes the value term, with $\eta<1/2<B$. The integral of $e^{-(B-1/2)|v|}$ is finite and the selected mass decays like $O(e^{-(1/2-\eta)|T|})$. These strict inequalities serve separate purposes. This is a conditional handoff. The interpolation construction and the original arithmetic inequality are still required.

## 2 Infinite sampling

[Corollary 13.13, pp. 105 ff.](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/Synthetic-arithmetic-cohomology-I-Construction-and-Riemann-Roch-December-25-2026/build/main.tex#L8984-L9079). In turns the sample times are $t_n=n+\sqrt2 n^2$. On a subsequence $n=dj+r$, a nonzero frequency difference $w$ gives quadratic and linear coefficients

$$
w\sqrt2 d^2,\qquad dw+2rdw\sqrt2 .
$$

If the first is rational, $w\sqrt2$ is rational and nonzero. Then $w$ is irrational and the second is irrational. This covers each periodic label separately. For an irrational quadratic coefficient, average the exponential sequence over its first $H$ shifts. The mean square of that average tends to $1/H$ since every unequal pair of shifts has irrational linear difference and hence zero mean by a geometric sum. The shifted means differ from the original by $O(H/N)$. Send $N$ and then $H$ to infinity. A rational quadratic coefficient instead permits splitting into residue classes and summing the remaining irrational linear phase.

With the stated absolute convergence this justifies termwise averaging. Centering removes the constant and character orthogonality separates the labels. The kernel is nonzero at each frequency because the transform of a nonzero compact bump cannot vanish on an interval. The spectral identity and construction of the length objects remain inputs.

**Exact versus approximate.** For distinct positive $m,n$, $t_m/t_n$ is irrational by comparing the rational and $\sqrt2$ coefficients. Thus two exact unit phasors at those times distinguish a single frequency. But take $p=26102926097$, $q=18457556052$. Since $p^2-2q^2=1$,

$$
(qn+pn^2)-q t_n=\frac{n^2}{p+q\sqrt2}<10^{-6}\qquad(1\le n\le100).
$$

[Sampling.lean](Sampling.lean) checks the irrationality split, the two-sample test and this bound. The example compares abstract single waves. It asserts nothing about the existence or separation of a particular pair of Artin zeros.

## 3 The first flat step

[Theorem 52.21, p. 359](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/Synthetic-arithmetic-cohomology-II-Comparison-to-Galois-cohomology-December-25-2026/build/main.tex#L30420-L30566). After quotienting by the indicated point classes, the proof uses an exact sequence with ends $C/p^m C$ and $\mathcal T[p^m]$, realized by the exact functor in the paper. The successive normalized length increment is the rank of $C$ plus two nonnegative terms. One counts surviving cyclic summands, the other measures the next torsion-layer index.

Equality of adjacent lengths forces rank zero. A flat torsion step also rules out higher orders, since a suitable multiple of any element of higher order would give an element of order $p^{m+1}$. This implication uses finite levels. For the converse the cited finiteness theorem supplies eventual termination. With finite exponent lists the computation becomes

$$
b_m=mr+\sum_i\min(m,e_i),\qquad b_{m+1}-b_m=r+\#\{i:e_i>m\}.
$$

The edge case $m=0$ works. Lengths alone do not separate the two lists. The paper uses maps as well. Reduction on the point quotient is onto and ascent on the other end is injective, which isolates the relevant cokernels and kernels.

**Finite test.** For every $N$, the profiles $m$ and $\min(m,N+1)$ agree through level $N$, despite different eventual slopes. [Plateau.lean](Plateau.lean) rules out a uniform reader of a fixed prefix of these abstract numerical profiles. The paper already cautions against inferring nonspanning from a finite run. The examples do not assert arithmetic realization.

## 4 The possible singularity

[Section 90 and Proposition 90.1, p. 624](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/Synthetic-arithmetic-cohomology-III-Periods-heights-and-regulators-December-25-2026/build/main.tex#L52336-L52408). A planar-density limit is weaker than an ordinary limit. The important additional hypothesis is that the distributional Laplacian divided by $2\pi$ is a locally finite signed measure, supplied here by [Proposition 86.4](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/Synthetic-arithmetic-cohomology-III-Periods-heights-and-regulators-December-25-2026/build/main.tex#L51364-L51421). On a disk where the function is harmonic away from zero, that measure is supported at zero and must be $c\delta_0$. Derivatives of a point mass would invalidate this deduction for a general distribution.

Subtract $c\log|z|$. The remainder has zero distributional Laplacian and a harmonic representative. One way to see the latter is to convolve with two radial smooth probability kernels of small support. Away from the boundary each smoothing is harmonic. Applying the other kernel fixes it by the mean value property. Interchanging the kernels identifies the smoothings, which recover the original remainder in local $L^1$.

A finite density limit provides a sequence approaching zero, outside the exceptional null set, along which the representative tends to that limit. A nonzero logarithmic coefficient cannot do so. [The last scalar step is formalized](Estimates.lean). This also checks the factor of two in passing from the marked potential to its half. The argument uses the marked limit only under its fullness and nonzero determinant conditions.

## 5 The spacing of the samples

[Corollary 15.7, p. 106](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/The-strong-Birch-and-Swinnerton-Dyer-conjecture-for-elliptic-curves-over-Q-December-25-2026/build/main.tex#L8998-L9071). A real harmonic discrepancy $h$ on a right subchart is invariant under complex conjugation. Rolle’s theorem supplies a zero of $h_x$ between consecutive real zeros. Symmetry gives $h_y=0$ there. Thus $h_x-ih_y$ has actual complex zeros. Without symmetry $h(z)=\Im z$ would defeat that argument.

The map [used in the paper](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/The-strong-Birch-and-Swinnerton-Dyer-conjecture-for-elliptic-curves-over-Q-December-25-2026/build/main.tex#L426-L446) is

$$
\phi(t)=t-1+\sqrt{1+t}-\sqrt2,\qquad O=\phi(\Re t>1/2).
$$

The expanding difference quotient keeps a smaller right subchart away from the boundary. The polynomial area bound and the interior gradient estimate then give polynomial growth for the derivative on that subchart. After pullback and division by a power of $1+t$, the resulting function is bounded on a half-plane. On the arithmetic sample tail, the real preimages of the intermediate zeros grow linearly. Their disk distances from the boundary have divergent sum, which forces the bounded function to vanish. This gives a constant discrepancy, fixed by its limiting value. Removing locally finitely many points from a plane domain preserves path connectivity, so harmonic uniqueness extends the conclusion as asserted.

### A sharp finite control

Here we impose a separate unit bound on a holomorphic function on $O$. This is a test of the analytic mechanism. Let $x_j>0$ be distinct sample points where the function vanishes and let $t_j=\phi^{-1}(x_j)>1$. In the disk coordinate $w=(t-1)/t$, the center $z=0$ corresponds to $w=0$. Put $a_j=1-1/t_j$. The exact largest possible central modulus for $N$ samples is

$$
\prod_{j=1}^N a_j .
$$

Divide out the finite product of $(a_j-w)/(1-a_j w)$. All singularities at the zeros are removable. The factors have modulus one on the unit circle, so the quotient has modulus at most one by the maximum principle on circles tending to that boundary. The product itself attains the bound. This same argument, after dividing out any zero at the origin, proves the divergent-sum obstruction used above, since $\log a\le -(1-a)$.

For $x_j=j$, $\phi(j+1)>j$, so $t_j<j+1$ and the product is at most $1/(N+1)$. [Lean checks this last finite bound](Estimates.lean). For $x_j=2^j$ we have $t_j\sim2^j$ and the product has a positive limit. More generally the Rolle argument still works for increasing unbounded positive samples with divergent reciprocal sum, since the intermediate zeros lie below the next sample and $\phi(t)\sim t$.

### A sparse substitute fails even with decay

This example is our stress test of a change to the sampling rule. Define

$$
P(z)=\prod_{j\ge1}(1-z/2^j),\qquad
F(z)=1+e^{-19-9z}P(z),\qquad h(z)=\log|F(z)|.
$$

The product converges locally uniformly. Since $\log(1+x)\le\sqrt x$ for $x\ge0$ (differentiate in $\sqrt x$), we have $\log |P(z)|\le(1+\sqrt2)\sqrt{|z|}$. For $z=\phi(t)$ in $O$, $|z|\le 6|1+t|$ and $\Re z\ge -2+\sqrt{|z|/12}$. Consequently

$$
|F(z)-1|\le \exp\big(-1+(1+\sqrt2-9/\sqrt{12})\sqrt{|z|}\big)\le e^{-1}.
$$

Thus $h$ is harmonic on the chart, reflection symmetric and exponentially small on every moving disk $D(T,\beta T)$ with fixed $0<\beta<1$. On the whole plane $h$ is locally integrable with a locally finite zero-counting curvature measure. Its positive part on $|z|\le R$ is $O(1+R)$. The sub-mean inequality at zero bounds the integrated negative part by the integrated positive part, so the absolute area integral is $O((1+R)^3)$.

Yet $h(2^j)=0$ for every positive $j$, while $h(0)=\log(1+e^{-19})>0$. These are analytic properties only. We have constructed neither an arithmetic section system nor a counterexample to the actual progression theorem.

## 6 Moving disks

[Example 7.1 and Proposition 7.3, pp. 27–28](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/Synthetic-arithmetic-cohomology-IV-L-functions-of-abelian-varieties-December-25-2026/build/main.tex#L2226-L2371). The paper’s factor $1+\epsilon(e^{-2z}-e^{-z})$ is one at zero and decays toward one on the right. Its roots in $e^{-z}$ have modulus $\epsilon^{-1/2}>e^2$, outside the chart. This tests a different ambiguity from the doubling example.

For the lower bound let $g$ be bounded by one on the right half-plane, $M_T$ the supremum on $D(T,\eta T)$, and $w=(t-T)/(t+T)$. At $|w|=\rho=\eta/4$, $|t-T|\le 2T\rho/(1-\rho)<\eta T$. The annulus comparison for $\log |g|$ majorizes it by $\log M_T\,\log|w|/\log\rho$. Fix a point $t$ with $g(t)\ne0$. Since $T\log|w|\to-2\Re t$, rearranging gives

$$
\liminf_{T\to\infty} T^{-1}\log M_T
\ \ge\ \frac{|\log\rho|}{2\Re t}\log|g(t)|.
$$

We checked the direction of the negative logarithms. Applying the bound to the normalized complex derivative of a nonconstant real harmonic function and using the interior estimate costs only a polynomial factor. Constants are immediate. Ordinary exponential decay is compatible with this lower bound. One needs a conflicting bound, for example decay faster than every fixed exponential on the same disks. How the requisite upper estimates arise for the arithmetic potentials remains outside this check.

## 7 The missing phase

[Paper 6, Theorems 1.2–1.3](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/Synthetic-arithmetic-cohomology-IV-L-functions-of-abelian-varieties-December-25-2026/build/main.tex#L301-L352) supplies an order and a modulus. A unit and its negative would share both. [Paper 7](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/The-Birch-and-Swinnerton-Dyer-conjecture-for-abelian-varieties-over-number-fields-December-25-2026/build/main.tex#L343-L417) uses an Euler logarithm on the right, real on the real ray. Its exponential is positive there. Consequently the continued quotient by the positive real power $(s-1)^r$ approaches a positive value if it has a nonzero limit. In the alternative route, a holomorphic quotient of modulus one almost everywhere has that modulus everywhere by continuity, is constant by open mapping and has constant one by the same real limit. [The two arguments are distinguished here](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/The-Birch-and-Swinnerton-Dyer-conjecture-for-abelian-varieties-over-number-fields-December-25-2026/build/main.tex#L458-L517).

**Use of cancellation.** [Proposition 1.4](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/The-Birch-and-Swinnerton-Dyer-conjecture-for-abelian-varieties-over-number-fields-December-25-2026/build/main.tex#L780-L805) excludes every nonnegative integral cyclotomic power from the translate span. At one good prime the characteristic polynomial annihilates each translate by Cayley–Hamilton. Applied to the $m$th power it would give the scalar $D_p(p^m)\ne0$ since the roots have modulus $\sqrt p$. This checks that particular hypothesis for the indicated trace given the purity input.

In the window centered at $m$, the varying test $w(t)e^{(1-s)t}/(m+t)$ has $C^k$ norm $O(1/m)$ on fixed support, uniformly for $s$ in a fixed compact subset. With $\sigma=\min\Re s>1$, choose $0<\varepsilon<\sigma-1$. The majorant $m^{-1}e^{m(1-\sigma+\varepsilon)}$ is summable. Higher powers cost $O(p^{1-2\sigma})$ per prime, also summable. [Lean verifies the scalar majorant](Estimates.lean). There is no positive margin at $\sigma=1$.

**Apparent loop.** [Paper 6 uses Paper 7’s nonvanishing](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/Synthetic-arithmetic-cohomology-IV-L-functions-of-abelian-varieties-December-25-2026/build/main.tex#L1341-L1353), while Paper 7 uses Paper 6’s volume result. [Paper 7 explicitly separates the arguments](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/The-Birch-and-Swinnerton-Dyer-conjecture-for-abelian-varieties-over-number-fields-December-25-2026/build/main.tex#L509-L534). The sign calculation needs cancellation and local factors before it needs a central modulus. We found no loop in these uses. The uniform trace estimate itself, its arithmetic predecessors and the construction giving the absolute volume remain unverified here.

## 8 The four derivatives

[Quintic example](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/Artin-twists-and-the-equivariant-Birch-and-Swinnerton-Dyer-conjecture-December-25-2026/build/main.tex#L226-L269) and [Theorem 11.1, p. 57](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/Artin-twists-and-the-equivariant-Birch-and-Swinnerton-Dyer-conjecture-December-25-2026/build/main.tex#L4824-L4851). Conjugation and total order four restrict the nonnegative orders to $(a,2-a,2-a,a)$ with $a=0,1,2$. The regular representation of a five-cycle splits into its five eigenlines. Removing the constant line leaves one of each nontrivial character. The paper’s individual order theorem, if granted, thus selects $a=1$. The product alone would not.

**Finite calculation.** [The printed relations and normalization](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/Artin-twists-and-the-equivariant-Birch-and-Swinnerton-Dyer-conjecture-December-25-2026/build/main.tex#L4917-L4982) give a demanding independent replay. We start with the projective line of size 390, identify opposite signs by oddness and set the two fixed columns to zero. For determinant-one steps the coordinate is $d/c$. We included both the reversal and triangle equation at every projective label, even when redundant. Continued fractions start at infinity and each column pair is oriented separately.

| Recomputed quantity | Result |
| --- | --- |
| Reversal and triangle rows, rank | 780 rows, rank 162 |
| Free columns | 32, including 193 |
| Selected Hecke determinant in increasing order | 11,600 |
| Combined rank | 193 of 194 |
| Scale $m(193)=2$ | All 194 coordinates integral |
| Cusps of denominator 8 in odd numerator order | $1,1,-1,-1$ |
| Weighted sums at denominator 44 in inverse character order | $-4,0,4,-8,8$ |

[The executable](symbols.py) also runs all Hecke equations first in reverse order and uses a second continued fraction ending in one. The solution agrees after normalization. These are different checks of the same printed system. We have not derived its modular identification from first principles.

**Downstream checks.** Write $W=-1+u^2-2u^3+2u^4$. Reduction modulo $1+u+u^2+u^3+u^4$ gives

$$
u^2W(3+4u-4u^3-3u^4)=-5.
$$

Given the two [squared norms and valuations](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/Artin-twists-and-the-equivariant-Birch-and-Swinnerton-Dyer-conjecture-December-25-2026/build/main.tex#L4984-L5033), the ratio of the magnitudes is $(11+5\sqrt5)/2$. The two lists of least residues are $(8,6,4,2)$ and $(4,8,2,6)$. Both sum to 20. With integrality and the stated valuation of the product, none can increase by ten. Taking conjugate differences gives rows $(6,2)$ and $(-2,6)$ with determinant 40. Thus a multiplicative relation modulo roots of unity has both exponents zero. [Lean checks the algebra](Quintic.lean). This leaves the valuation inputs and the connection to actual complex derivatives as distinct obligations.

# Exposition and organization

The clearest handoffs explicitly identify the observation and the extra information. Paper 3 distinguishes a plateau from the absence of a plateau. Paper 8 explicitly displays all three possible order allocations before invoking the individual theorem. A comparable dependency diagram would help at the transition between Papers 6 and 7, especially where later applications point backward to earlier results.

# Claim and scope assessment

[Paper 7’s central theorem](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/The-Birch-and-Swinnerton-Dyer-conjecture-for-abelian-varieties-over-number-fields-December-25-2026/build/main.tex#L155-L170) concerns the union of a right half-plane with a disk at one. It does not assert global continuation of the original function for arbitrary abelian varieties. [Paper 8’s statement](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/Artin-twists-and-the-equivariant-Birch-and-Swinnerton-Dyer-conjecture-December-25-2026/build/main.tex#L183-L215) distinguishes the logarithmic derivative, the original function and rational-valued characters. The special quintic calculation should not be generalized into a phase formula for every twist.

The review establishes the narrow implications and finite computations identified above. It gives no decision on the correctness of the full conjectural package, global priority, or reliability of a model.

# Questions for the authors

1. Is there a short dependency list for the version of Paper 7, Proposition 1.4 needed only for the untwisted weight-one case? An explicit list would separate that verification project from the central comparison.
2. Could the hypotheses used for the simultaneous realization in Paper 4, Proposition 86.4 be collected with their precise upstream locators?
3. Is there an author-generated normalized list of the 194 symbols for a direct comparison independent of the final five weighted sums?

# Suggested revisions

Publish a result-level dependency map separating prerequisites from later applications. Include the sign and window normalization at the interface of Papers 6 and 7. Attach a small exact test vector for Paper 8. These suggestions concern verification and exposition. We have no demonstrated mathematical correction to propose.

# Overall assessment

A selection of meaningful checks passed in each manuscript. The two strongest reproducible results here are the exact finite computation in Paper 8 and the distinction between finite and infinite sampling in Papers 2, 3 and 5. The next high-value review would trace the full proof of the uniform trace bound through its prerequisites. No whole-family certification follows from this pass.
