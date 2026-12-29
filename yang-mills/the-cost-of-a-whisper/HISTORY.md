# What a grid of thin paths costs

[Start here](README.md) · [The continuum comparison](PROOF.md) · [Checks](VERIFY.md)

This is a hand proof with Lean components. The claim concerns the pure Wilson law on a specified finite slab. It concerns neither a general blocked action nor fields already smeared over thick regions.

## 1. The claim

Use fundamental SU(2), plaquette exponent $\beta\,\mathrm{ReTr}/2$ up to additive constants, $\beta>0$, periodic spatial side $N=Mr$, open time and the stationary vacuum process. Read straight links of length $r\ge4$ on a coarse four-dimensional grid, including temporal products. Use $M\ge4$ so every simple cycle has length at least four. With $L$ coarse temporal intervals we have

$$
V=(L+1)M^3,\qquad J=(4L+3)M^3.
$$

Write $b=I_2(6\beta)/I_1(6\beta)$ in terms of the modified Bessel functions and $u=b^{r-2}$. Take any centered square-integrable, gauge-invariant function $F$ of this record. Its raw norm is taken in the actual path law. Put $z=\mathbb E[F\mid X_0]$ in the stationary representation. Equivalently multiply by the fine vacuum in the Haar representation. Let $T$ be the normalized physical transfer across one fine tick. Then

$$
\boxed{\quad \|Tz\|\ \le\ \min\{1,\sqrt V(2048u)^4\}\ \|F\|_{\rm raw}.\quad} \tag{1}
$$

A simple subgraph of the grid may be used with just its incident vertices. Count the entire set of locations a data-dependent reader could inspect. On a forest every invariant function of the edge labels alone is constant. For a sum of recordings, add the separate bounds by the triangle inequality. In particular a fixed number of local experiments need not pay for the whole box.

For parallel edges or triangles, use the ungauged bound from §3 or redo the support count with the actual girth. Wrapped sides two and three are excluded from (1). Arbitrary intermediate slices, extra endpoint matter, open color indices, thick links and flow operations have no guarantee here.

## 2. Where the conditioning happens

The reference is the stationary, two-sided law of [Shabir, Gunara and Faizal, (U.245)–(U.248)](https://arxiv.org/pdf/2612.30552v1#page=525), restricted to a finite open slab from fine time $-1$ to $Lr+1$. The path geometry is [Example G.7](https://arxiv.org/pdf/2612.30552v1#page=170). This is our particular choice of recording.

Start in temporal gauge. Restore temporal links before marking anything. Fix the frames on slice $-1$ and integrate independent Haar frames at every later vertex. The successive frame differences give independent Haar time links by a triangular change of variables. For fixed frames the spatial Haar measures are unchanged. The temporal interactions become full plaquettes, and endpoint vacuum and half-slice factors stay on the two outside slices by gauge invariance. This gives the Wilson density against product Haar with the stated boundary factors. The past slice is unchanged. An invariant coarse observable has the same value before and after this operation. In temporal gauge one may equivalently transport each spatial layer back through the recorded coarse time links. All required temporal transport must be included in the count.

Leave the first and last fine bonds of each sampled edge unmarked and mark its other $r-2$ bonds. Condition on every unmarked link, writing $y$ for this environment. No elementary face contains two marked bonds. Parallel paths lie at least $r$ apart transversely. Collinear bonds cannot be two sides of an elementary face. Perpendicular coarse lines intersect only at coarse vertices, whose incident end bonds were left out. This applies to all four directions. Each marked bond sees six plaquettes. The conditional law therefore factors exactly over marked bonds. The outside factors contain none of them.

Identify SU(2) with unit quaternions. For a single marked bond the conditional log density is linear on the four real coordinates, since each adjacent face contributes a linear functional of norm at most $\beta$, including reversed orientations. Up to a translation the density is proportional to $e^{s\cos\theta}$ with $0\le s\le6\beta$. The $J$ conditional product labels are independent. Prescribed end links only change their centers.

This is the disintegration step. It uses the fine action. One cannot condition the time links as if they were random while leaving temporal gauge fixed.

## 3. How a product approaches Haar

For the representation of dimension $m+1$, the normalized scalar Fourier multiplier of a central step is $I_{m+1}(s)/I_1(s)$. At $s=0$ use zero for $m>0$. See [Hnybida, section II](https://arxiv.org/pdf/1508.01416#page=2) for the Wilson character expansion. Directly, insert $\sin((m+1)\theta)/\sin\theta$ against class Haar $(2/\pi)\sin^2\theta\,d\theta$ and divide by dimension and normalization. The [Bessel recurrence](https://dlmf.nist.gov/10.29#E1) gives the ratio above.

Here is a useful uniform estimate. For $k\ge1$, the [integral representation](https://dlmf.nist.gov/10.32#E2) and differentiation give

$$
R_k(s)=I_{k+1}(s)/I_k(s)=\mathbb E t,\qquad
d\mu(t)\propto e^{st}(1-t^2)^{k-1/2}dt,\quad -1<t<1.
$$

The derivative of this mean in $s$ is a variance. With $w=|t|$ the conditional mean is $w\tanh(sw)$, increasing in $w$. Increasing $k$ by one reweights $w$ by the decreasing factor $1-w^2$, so the mean can only fall. For the last claim multiply the differences of the two monotone functions on independent copies and take expectations. Integration by parts of $e^{st}(1-t^2)^{k+1/2}$ gives

$$
(2k+1)R_k(s)=s\,\mathbb E(1-t^2)\le2s(1-R_k(s)).
$$

Consequently $0\le R_k(s)\le b\le 4\beta/(1+4\beta)<1$. The multiplier of one bond is a product of $m$ successive ratios. For the entire path the operator norm in that representation is at most $u^m$. Translations insert unitaries and preserve the estimate. Equivalently one can commute all central densities past all point masses under convolution. Character orthogonality then multiplies their scalar coefficients.

Thus each conditional edge density $p_e$ relative to normalized Haar satisfies, when $u\le1/8$,

$$
\|p_e-1\|_\infty\le \sum_{m\ge1}(m+1)^2u^m \le \sum_{m\ge1}(4u)^m\le 8u=:\eta .
$$

The absolutely uniformly convergent character series represents the density by uniqueness of coefficients. This also gives the ungauged estimate $\min(1,8\sqrt{J}u)$ by [The Quiet Grid's reciprocal argument](https://github.com/Grativy6/peer-review/blob/56c07eef3e0e68046b8005f3a4c09b05cabc8641/yang-mills/the-quiet-grid/JointMix.lean). For (1) we will use another cancellation.

## 4. Delete one vertex at a time

Assume $u\le1/2048$. For a vertex subset $B$, define $Z_B(x)$ by averaging the product of the densities on the induced edges over independent frames $h_v$ at vertices of $B$. Each factor is $p_e(h_s x_e h_t^{-1})$. Haar measure of every edge is normalized. For every invariant readout the conditional law can be replaced by $Z_{\rm full}$, since a change of frames fixes the readout and reference law. This applies to every real or complex function of that readout. The environment $y$ is held fixed.

For $v\in B$, integrate all its incident edge variables using Haar. This gives $Z_{B-v}$. Thus $q_v=Z_B/Z_{B-v}$ is exactly the conditional density of the incident edges given the rest, under this marginal. Strict positivity holds throughout.

Expand each factor as $1+(p_e-1)$. Any selected edge set with a vertex of degree one integrates to zero over the frame there. Distinct components factor. Separate the component $C$ containing $v$ from all remaining components. This gives the identity

$$
Z_B-Z_{B-v}=\sum_{C\ni v} w(C)\,Z_{B\setminus V(C)},
$$

where $C$ runs over connected nonempty edge sets with no leaves. Here $w(C)$ is the frame integral of the selected deviations. A set with $s$ edges has $s\ge4$, at most $s$ vertices, and $|w(C)|\le\eta^s$. All unselected edges touching a chosen component contribute the factor 1. The remaining expansion therefore uses precisely the induced graph outside the component.

There are at most $8^{2s}$ such sets through a given vertex. Double every edge of a connected set and choose an Euler walk starting at $v$. The walk determines the support, and there are at most eight choices per step. Also

$$
Z_{B-v}\ge(1-\eta)^{8s} Z_{B\setminus V(C)}\ge 2^{-s} Z_{B\setminus V(C)} .
$$

Indeed, removing the other vertices deletes at most $8s$ positive factors, each at least $1-\eta$, and $\eta\le1/16$. No independence of the averaged orientations is being assumed. Dividing by $Z_{B-v}$ gives the volume-independent estimate

$$
|q_v-1|\le\sum_{s\ge4}(128\eta)^s
\le2(1024u)^4\le (2048u)^4=:\delta\le1 .
$$

A tree component contributes nothing. This is why a single link gives the wrong exponent for an invariant observation.

## 5. Keep the square root of the volume

For a conditional density $q$ of mean one relative to Haar and $|q-1|\le\delta$, integrate $(1-\delta^2)/q\le 2-q$ and $(q-1)^2\le\delta^2$. Integrating vertices in the preceding order gives, with $H$ product Haar and $Z=Z_{\rm full}$,

$$
(1-\delta^2)^V\int Z^{-1}dH\le 1,\qquad
\int Z^2dH\le(1+\delta^2)^V.
$$

The [Lean integration step](StarCost.lean) allows the new conditional density to depend on all old variables. It needs the normalized conditionals and their bounds as inputs.

For a centered environment function $g$ and invariant $F$, subtract $c=(1-\delta^2)^V$ from $Z$ in the mixed integral. Weighted Cauchy–Schwarz gives

$$
|\mathbb E(\overline g F)|^2\le
\|F\|_{\rm raw}^2\|g\|^2\sup_y\int (Z-c)^2/Z\,dH
\le V\delta^2\|F\|_{\rm raw}^2\|g\|^2 .
$$

Here the $F$-norm uses the true marginal. This matters even for indicators of very rare sets. Approximate by continuous functions on the compact sample space and average the approximations over gauge frames if needed. Passing to $L^2$ follows from contraction and Cauchy–Schwarz. The complex calculation uses absolute values in the same inequality.

The slice $X_{-1}$ is part of the environment. By the stationary Markov law and reversibility, $\mathbb E[F\mid X_{-1}]=Tz$ in ground-state coordinates. This proves (1). If $u>1/2048$ contraction already suffices for $V\ge1$. An empty record gives zero after centering. If the whole record starts strictly later and all the selected bonds avoid the initial slice, the same argument with $X_0$ in the environment bounds $\|z\|$ directly.

## 6. Which scale is actually sharp?

For the **full grid** above, measure discrepancy by the conditional, gauge-averaged chi-square divergence from product Haar, $\chi_y^2=\int (Z-1)^2\,dH$. At the environment with all links equal to the identity, every tilt equals $6\beta$ and is centered at the identity. Each edge matrix then has conditional mean $u I$. A square's fundamental character has Haar mean zero, squared norm one and conditional mean $2u^4$. This character is gauge invariant. Pack $\lfloor M/2\rfloor^2 M(L+1)\ge V/9$ vertex-disjoint spatial squares in parallel planes. Their characters are orthonormal. Bessel's inequality and §5 give

$$
\frac49 V u^8\ \le\ \sup_y\chi_y^2\ \le\
\exp\!\big(2048^8 V u^8\big)-1 \quad (u\le1/2048).
$$

The lower bound holds at every $u$. The identity environment need not have positive atom mass. Continuity and full support allow the same lower bound on the essential supremum. The two bounds prove that uniform conditional chi-square tends to zero **exactly when** $V u^8\to0$. The constants are deliberately loose. This equivalence is for worst-case conditional discrepancy. It supplies no lower bound on the probability of that environment, on a physical autocorrelation or on the gap.

The exact threshold can be written $8(r-2)\log(1/b)-\log V\to+\infty$. The [fixed-order asymptotic expansion](https://dlmf.nist.gov/10.40#E1) yields $\log(1/b)=1/(4\beta)+O(\beta^{-2})$ as $\beta\to\infty$. Use the exact formula near the threshold because the error multiplies the path length.

## 7. The price

If a positive-time return tends to $s>0$, eventually $\|Tz\|\ge\sqrt{s/2}$ by [Later.price](PositiveTimes.lean). Thus (1) forces

$$
\|F\|_{\rm raw}\ge
\frac{\sqrt{s/2}}{2048^4\sqrt V}\,
\exp\!\left(4(r-2)\log(1/b)\right).
$$

With zero and every integer time matched as in [the other comparison](PROOF.md), replace the numerator by any fixed number below the limiting physical norm. In particular, for bounded $\sqrt V\|F\|_{\rm raw}$ and fixed nonzero limiting return, $r=O(1+\beta)$ is necessary. On a hypothesized path with $\beta=O(\log(1/a))$ and polynomially bounded cost in $1/a$, $r=O(\log^2(1/a))$ is necessary. A fixed positive physical length $ar$ is impossible under these hypotheses. This is a limit on what thin products at that price can see. It gives no minimum length in spacetime and no sufficiency in the converse direction.

For $\beta=8$, $r=512$, $M=8$, $L=3$, even replacing $b$ by $32/33$ gives a coefficient below $4.36\times10^{-13}$. A unit one-step output costs more than $2.29\times10^{12}$ in raw norm. [Exact checks](loops.py) compare squares of rationals. This is a bound at illustrative parameters, with no proposed tuning or experimental measurement.
