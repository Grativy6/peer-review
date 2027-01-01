# A two-sided clock for a fixed bare perimeter

[Overview](README.md) · [Other readers](BOX.md) · [Kernel scope](MAP.md)

**Proposed hand theorem.** Use the fundamental SU(2) Wilson law on a finite cubic periodic spatial lattice of side at least three. Take the stationary time limit at this lattice. Write $S=e^{-aH}$ in ground-state coordinates in the invariant sector, with the top eigenvalue normalized to one. Use the action $\beta\sum_p(1-\operatorname{Re}\operatorname{Tr}U_p/2)$, one term per elementary square. For a vertex-simple closed walk with $\ell$ edges take the real half trace $W$, $f=W-\mu W$, and $V=\|f\|^2_\mu$. Take the normalized spectral law $\nu$ of $X=aH$ in the state $f/\sqrt V$. Thus

$$
R(s)=\langle f,S^s f\rangle/V=\int e^{-sX}\,d\nu,\qquad q=\ell/\beta,\qquad \beta\ge1.
$$

The variable $s$ is measured in lattice ticks. These conclusions are about autocorrelation of the prepared state. Nothing here asserts decay of an individual excitation in real time.

## 1. A small return excludes too much low-energy weight

At least $k\ge\ell/7$ loop edges can be chosen with no two in a common spatial face. At most four opposite edges and the two incident neighbors of an edge conflict with it on a simple cycle. Greedy removal deletes at most seven at a time. For a walk using each unoriented edge at most once, but revisiting vertices, the bound $\ell/13$ follows by counting all other sides of its four incident faces. Use 13 in place of 7 throughout in that case.

In a three-slice segment condition on the two outside slices and all unmarked middle links. The chosen links are independent under the conditional law. Each has density proportional to $e^{\kappa t}$ on the unit quaternions, $0\le\kappa\le6\beta$, where $t$ is the axial coordinate. We recall the [moment calculation](https://github.com/Grativy6/peer-review/blob/6c62f917101663851d4679e0620a3c8dbc549912/yang-mills/four-long-loops/PROOF.md#one-link-moments). For $B=\mathbb E(1-t^2)$,

$$
3\mathbb E t=\kappa B,\qquad
0\le \mathbb E t \le r=\frac{4\beta}{1+4\beta}.
$$

The second moment matrix is $(1-b)I/4+buu^\top$ for the tilt axis $u$. Integration by parts gives $b=(\mathbb E t)(\mathbb E_*t)$ with an extra factor $1-t^2$ in the starred law. This gives $0\le b\le r^2$. Inverting a link or translating by a known group element acts orthogonally. The first moments multiply in travel order. To compute a square only, the second moment can be replaced by a mixture of Haar and a point mass. One independent Haar factor suffices to make the product Haar. With $z=r^{2k}$ this gives

$$
|\mathbb E(W\mid\text{environment})|\le\sqrt z,\qquad
\mathbb E(W^2\mid\text{environment})\ge (1-z)/4,\qquad
V\ge(1-5z)/4 .
$$

Conditional expectation onto the next slice is a further projection. Centering only decreases the squared norm, so $\|Sf\|^2\le z$. Since $r\le e^{-1/(1+4\beta)}$, we have $z\le e^{-2q/35}$. Once $e^{-2q/35}\le1/10$, $V\ge1/8$ and

$$
\boxed{\int e^{-2X}\,d\nu\le8e^{-2q/35}.}
$$

## 2. The other inequality is an inverse estimate

A small return by itself cannot exclude an even faster decay. The missing comparison comes from using the auxiliary vector in [Four Long Loops](https://github.com/Grativy6/peer-review/blob/6c62f917101663851d4679e0620a3c8dbc549912/yang-mills/four-long-loops/RETURN.md#2-an-auxiliary-vector-for-the-joint-law) against **every** test.

The density of neighboring slices is $w(x)w(y)K(x,y)$ relative to product Haar at both ends. Here $K=e^{\beta x\cdot y}$ in the four real coordinates per link. The spatial half-weights, positive vacuum wave and leading normalization are included in $w$. The feature map has coordinates $\Phi_\alpha(x)=\sqrt{\beta^{|\alpha|}/\alpha!}\,x^\alpha$. Let $F$ be the multilinear extension of the loop trace minus its mean, with inverse links extended by quaternion conjugation. Using Haar measure $dU$, define

$$
X_h=\int w(x)h(x)\Phi(x)\,dU(x),\qquad
Y=\int w(y)F(\beta^{-1}\partial_y)\Phi(y)\,dU(y).
$$

The derivatives act only on the feature map. At every finite size the finite-order differentiated exponential series converges locally in feature norm. There is no differentiation of the vacuum law. For real invariant $h$,

$$
\|X_h\|^2=\langle h,Sh\rangle,\qquad
\langle X_h,Y\rangle=\langle h,f\rangle_\mu .
$$

Indeed the derivative of the kernel replaces the polynomial argument by $x$, and the pair law has marginal $\mu$. Extension from continuous to square-integrable tests follows by density and contraction. The product rule and equal marginals give

$$
M:=\|Y\|^2\le \langle f,Sf\rangle+
\sum_{j=1}^{\ell}\binom{\ell}{j}\beta^{-j}4^{j-1}
\le V+\frac{(1+4/\beta)^\ell-1}{4}.
$$

For clarity, the order-$j$ cross term before the inequality is the expectation under the pair law of the product of the same derivatives at the endpoints, summed with weights $\beta^{-j}/\alpha!$. This follows by applying $F(y+\beta^{-1}\partial_x)$ to $F(x)$ and expanding. Each link occurs once, so the derivatives choose $j$ different links. For each fixed set of slots, summing squares over the four basis choices in one differentiated slot gives one by norm preservation. The other $j-1$ choices supply $4^{j-1}$. Use Cauchy–Schwarz at the two endpoints.

**No domain assumption on $S^{-1}f$ is needed.** Put $h=g(aH)f$ for a bounded nonnegative measurable $g$. Cauchy–Schwarz against $Y$ gives

$$
\left(\int g\,d\nu\right)^2\le \frac M V\int e^{-X}g^2\,d\nu .
$$

Set $g=\min(e^X,n)$. The right integral is at most $\int g\,d\nu$. Monotone convergence and $V\ge1/8$ now give

$$
\boxed{\int e^{X}\,d\nu\le M/V\le 2e^{4q}.}
$$

[Inverse.lean](Inverse.lean) checks the truncation passage from the displayed dual inequality. The feature and Wilson identifications are hand arguments.

## 3. All time and energy scales for this class

Write $B=q/35-\tfrac12\log 8$ and $U=4q+\log 2$. Jensen gives $B\le\mathbb E X\le U$. Convexity of the exponential and concavity of $x^{s/2}$ yield

$$
e^{-sU}\le R(s)\le e^{-sB},\quad 0\le s\le2 .
$$

The lower inequality holds for every $s\ge0$. For later times the upper bound at two ticks still holds by monotonicity. [Moment.lean](Moment.lean) and [BothEnds.lean](BothEnds.lean) check these implications from the two moment hypotheses. For $B>\log(2)/2$, continuity and strict decrease give a unique half time in the interval

$$
\frac{a\log2}{4q+\log 2}\le t_{1/2}
\le\frac{a\log2}{q/35-\frac12\log 8}.
$$

Indeed the vacuum is the only zero mode of the finite physical transfer and the signal is centered. Also by exponential Markov inequalities

$$
\nu\{X\le q/70\}\le 8e^{-q/35},\qquad
\nu\{X\ge5q\}\le 2e^{-q}.
$$

Thus at fixed $P=a\ell>0$ with logarithmic running, the typical excitation energy of this state is between constant multiples of $P/(\beta a^2)$ with probability tending to one. The fractional half time has order $a^2\beta/P$. In particular it is $o(a)$. Every fixed physical energy window loses the normalized signal. This does not locate the spectrum's bottom. Small surviving weight can still set the asymptotic long-time slope.

## 4. Linearly averaging the traces does not in general cure it

Consider $m$ vertex-simple loops, all lengths between $\ell$ and $C\ell$ for fixed $C$. For every pair suppose at least one loop has at least $c\ell$ edges absent from the other, for fixed $c>0$. Require $\log m=o(q)$ and $q\to\infty$. Use any nonzero real linear combination of centered traces, normalizing its coefficient vector to Euclidean length one.

Mark independent edges from the exclusive set of the richer loop for that pair. The other trace is fixed by the conditioning. The off-diagonal covariance magnitude is at most $e^{-cq/35}+e^{-2q/35}$. Pairwise choices need not use the same marked set. By row sums and the diagonal variance floor, the total variance is at least $1/16$ eventually. Triangle and Cauchy–Schwarz now give
$$
\int e^{-2X}d\nu\le16m e^{-2q/35},\qquad
\int e^X d\nu\le32m e^{4Cq}.
$$
For the second bound take the same linear combination of the auxiliary vectors and use $\|Y_i\|^2\le 2e^{4Cq}$. The earlier argument applies with the logarithmic losses in the exponents. Complex weights follow by combining real and imaginary parts for a real transfer.

This covers all distinct translates of a grid square in a fixed physical band inside a nonwrapping coordinate chart. A change of position leaves at least one full side exclusive relative to the other square. The number of translates is polynomial in $1/a$. It does not cover multiplying the traces, replacing links by gauge-covariantly flowed links or curves that share almost every edge.
