# What has to move together?

[Overview](README.md) · [Experiment](https://grativy6.github.io/peer-review/yang-mills/the-long-clock/explore.html) · [Source and replay guide](VERIFY.md)

## 1. Which trajectory?

We use the definitions in the authors’ [Lean revision 146](https://github.com/aslone186/yang-mills-mass-gap-lean/releases/tag/v1.0.0). On the stationary SU(2) branch, at depth $n$ and volume index $j\ge0$,

$$
a_n=A2^{-n},\qquad \beta_n=4/u_n^2,\qquad N_{n,j}=(j+2)2^n .
$$

Here $A>0$, $N_{n,j}$ counts links per spatial side and the physical side is $A(j+2)$. This parametrization covers every compatible side in Variational135. Take $j$ large at a fixed $n$, then take $n$ large. More precisely, eventual statements hold for every sufficiently large $n$ and then every sufficiently large $j$, with the inner threshold allowed to depend on $n$. The Lean filter resolution implements that order. It also yields convergence on any subsequence eventually meeting those thresholds.

The supplied coupling $u_n>0$ is subject to PhysicalRunning when we convert to a depth estimate. In the release's convention this gives $\beta_n/n\to8 b_0\log2$ for $b_0>0$. We do not identify a guessed coefficient sequence with a tuned action. [WilsonRun](WilsonRun.lean) invokes the authors’ actual su2_running_test and preserves the vacuum, positive transfer, periodic spatial sides and stationary reflection-positive law. Most of the estimates below hold before choosing a running law.

## 2. The signal and the two clocks

Suppress the indices. Let $T$ be the normalized physical transfer over one fine step. Write $c_j=\operatorname{Re}\langle z,T^j z\rangle$. Use $k=\lceil1/a\rceil$ and the heated signal $v=T^k z$. Its stationary version is $f$ on one spatial slice. Define

$$
N=\|v\|^2=c_{2k},\qquad r=c_{2k+1},\qquad
\Delta=N-r .
$$

Here $N$ means signal strength, distinct from the spatial side above. The auxiliary update is measured by $D=\mathbb E|f(X'_0)-f(X_0)|^2$. Its time $s$ belongs to the auxiliary experiment. It has no assumed relation to the physical time until a budget is specified.

### A bound paid from positive physical time

The $c_j$ are nonnegative and decreasing. Their differences $c_j-c_{j+1}$ decrease by positivity and Cauchy–Schwarz applied to powers of the positive square root of $T$. For $j\ge\lceil2/a\rceil$, sum these differences from $k$ to $j$. There are at least $1/a$ terms, and each is at least the last. Thus

$$
0\le\Delta\le a\,c_k .
$$

For any fixed integer $h\ge2$, $0\le hk-\lceil h/a\rceil<h$, so the error in using $c_{hk}$ for $c_{\lceil h/a\rceil}$ is at most $h a c_k$. Consequently convergence at times 1 and 2 to $F(1)$ and $F(2)>0$ controls $N$ and $r$ and leaves the unheated norm unconstrained. [ReturnClock](ReturnClock.lean) and [LongTest](LongTest.lean) check the estimates with upward rounding.

## 3. A stationary comparison that really moves

In the authors' stationary two-sided path law, condition on the full slice at time zero. The past and future are independent given this anchor. Reversibility makes them identical in law when run outwards. For any $h$,

$$
D_{\rm arms}(h)=\mathbb E |f(X_{-h})-f(X_h)|^2
 =2(\|v\|^2-\|T^h v\|^2).
$$

[WilsonArms](WilsonArms.lean) proves the identity using the actual ground-state isometry and the authors' path_observation_pair. At $h=k$ this equals $2(c_{2k}-c_{4k})$. With connected return matching at 1, 2 and 4 it tends to $2(F(2)-F(4))$.

To see strict positivity on a live word, center its continuum vector $w$ and let $S$ denote continuum heat evolution. Then $F(2)=\|S(1)w\|^2$ and $F(4)=\|S(1)S(1)w\|^2$. Equality would force $S(1)w$ to be fixed by the positive contraction, hence in the kernel of the generator. The vector is orthogonal to that kernel and has positive squared norm, a contradiction. This uses the supplied identification of the vacuum sector. No positive lower edge was postulated.

The order of the quantifiers is essential. [ArmLimit.uniform](ArmLimit.lean) proves, for supplied heat evolution, a nonzero centered state and a form-dense set $A_0$,

$$
\text{continuum spectral conclusion at }m
\ \Longleftrightarrow\
\forall x\in A_0,\quad
2(F_x(2)-F_x(4))\ge2(1-e^{-2m})F_x(2).
$$

The forward implication uses decay at time one. In reverse, Cauchy–Schwarz gives $F(3)\le\sqrt{F(2)F(4)}\le e^{-m}F(2)$. Apply it again to get $F(2)^2\le F(1)F(3)$ and cancel the positive factor, handling zero separately. This supplies the earlier one-and-two criterion. Merely knowing that each live word has some positive response leaves the common response open.

### What an unchanged nearby slice forbids

For any coupling of two stationary paths preserving the anchor, the two endpoint predictors $T^h f$ at that anchor agree. Subtract the common predictor. Each residual has squared norm $N-\|T^h v\|^2$. The squared norm of their difference is at most four times that quantity. This allows even adversarial dependence. Polarization in [Anchor](Anchor.lean) derives the mixed pairing from the path identity. The constraint can be weakened to agreement of all anchor observables in the physical sector.

Thus any such move satisfies

$$
D_{\rm pinned}(h)\le2D_{\rm arms}(h)
  \le 8ha\,c_k.
$$

For $ha\to0$ it cannot move a fixed fraction of a live signal. The first factor two is sharp for general pinned couplings. Two opposite fair signs have twice the squared separation of two independent fair signs. This is a finite control and makes no assertion of saturation on a Wilson lattice.

## 4. A full-slab speed limit

Now allow every slice to move. Work with the [two-order bridge construction](https://github.com/Grativy6/peer-review/blob/410c4cce6ef94223198782a8e3854186979e3e97/yang-mills/the-other-triangle/PROOF.md). Use the unpriced analytic inputs in [Refresh.Record](https://github.com/Grativy6/peer-review/blob/f1381d93e081ef5a726b6790c5a8aac04755f497/yang-mills/six-routes/Flight.lean). On a single pair, $H$ denotes the normalized integral of the symmetric conditional measurements. Put $G=2rH$. For a nonzero input $r>0$ by injectivity. A zero input has zero movement. In a complex field use the real direct sum of its real and imaginary components.

The previous estimates yield $\langle f,H\rangle=1/2$ and $4r\|H\|^2\le1$. With $y=\|Tv\|^2$, we also have $Ny\ge r^2$. Hence

$$
\begin{aligned}
\|f-G\|^2 &\le N-r=\Delta,\\
\|\nabla G\|^2 &\le 2r^2\beta\left(\frac1{y+r}-\frac1{N+r}\right)
 \le \frac{2r}{N+r}\beta\Delta\le\beta\Delta .
\end{aligned}
$$

These Hilbert norms include integration against the stationary law. The choice $2r$ controls both quantities by the same loss. [QuietCopy](QuietCopy.lean) checks the two inequalities. The analytic inputs include no Poincaré constant or required minimum displacement.

### The assumption about a simultaneous move

For an integer $b\ge1$, evaluate $G_j$ on disjoint pairs $(2j,2j+1)$ for $0\le j<b$. The starting and ending paths each have the stationary correlations of $f$. The auxiliary move has the representation of [Flight](https://github.com/Grativy6/peer-review/blob/f1381d93e081ef5a726b6790c5a8aac04755f497/yang-mills/six-routes/Flight.lean) on each pair with the same $s$. At each auxiliary time the velocities for distinct pairs are orthogonal in the joint $L^2$ space. Only these $b$ pairs need to satisfy the hypotheses. The signals and their final changes need not be independent.

One realization is exact canonical Hamiltonian evolution for a finite stationary open slab containing these pairs. Use the true stationary boundary weights and product kinetic energy. At any fixed auxiliary time the conserved Gibbs law has independent centered Gaussian momenta on the link factors. Conditional on the entire position, gradients of disjoint pair observables use disjoint velocities. Their cross expectation vanishes. The expected squared directional derivative of each is its integrated squared gradient. For a common independently randomized duration use its root mean square for $s$ and scale velocities by the random duration divided by $s$. Conditioning first on the chosen duration preserves orthogonality. Sobolev approximation gives the integrated identity for $G$. This is a hand argument using the earlier construction. A discretized simulation, other kinetic metric or update solely on a two-slice marginal need separate checks.

### Combining the copies

Let $B$ denote the difference between the two isometric evaluations, so $\|B\|\le2$. By stationary correlations, $\|f(X_0)-f(X_{2j})\|^2=2(c_{2k}-c_{2k+2j})\le4j\Delta$. Apply the surrogate estimate at each endpoint of the move. For $W=Bf(X_0)$ and $V_j=B G_j$,

$$
\|W-V_j\|^2\le(32j+8)\Delta,\qquad
\left\|\sum_{j<b}V_j\right\|^2\le b\beta s^2\Delta.
$$

For the second bound, sum the velocities at each time before integrating. Orthogonality eliminates the cross terms at that time. Jensen controls the time integral. It would be wrong to delete cross terms between already integrated changes. From $b W=\sum(W-V_j)+\sum V_j$ one obtains

$$
D=\|W\|^2\le(32b+2\beta s^2/b)\Delta .
$$

Take $b=1+\lceil s\sqrt\beta/4\rceil$. [BatchGeometry](BatchGeometry.lean) and [SlabSpeed](SlabSpeed.lean) give

$$
\boxed{D\le(64+16s\sqrt\beta)\Delta
\le(64a+16a\sqrt\beta\,s)c_k.}
$$

The constants are deliberately conservative. The number of required pairs grows with the proposed update time. The result does not let us take $b$ larger than the available interval of jointly controlled pairs.

## 5. Which clock survives?

At a bounded short budget $a\beta s^2\le\tau$ the last coefficient is at most $64a+16\sqrt{a\tau}$. For a matched signal with $F(2)>0$, the relative change $D/N$ therefore tends to zero. In fact, [RunningLimit.running_obstruction](RunningLimit.lean) gives the upper bound relative to $c_k$ uniformly over compatible volumes and qualifying updates at every duration $s\le s_{\max}(n)$ with $s_{\max}(n)\sqrt n/2^n\to0$. This uses PhysicalRunning and needs no matching at all. The bridge and flight inputs are in the predicate Slab.

If $D\ge\delta N$ and $16R F(1)<\delta F(2)$, then eventually $a\sqrt\beta\,s>R$. [WilsonClock.speed_limit](WilsonClock.lean) expresses this in the original coupling coordinates as $2As>R\,2^n u_n$. This is a necessary time scale, with the required lower coefficient depending on the chosen signal.

There is also a sufficient test. Suppose one can attain $D\ge\delta N$ with $a\sqrt\beta\,s\le R$ on arbitrarily fine successful cutoffs for each live member of a dense family, with common positive $\delta,R$. Then $\delta N\le(64+16\sqrt\beta\,s)(N-r)$. For $16mR<\delta$, eventually $m(64a+16R)<\delta$, hence $r\le e^{-ma}N$. Log convexity propagates this one-step cap backwards to bound the second physical reading by the first times $e^{-m(1-a)}$. Pass through the matched limits on the good cutoffs. [WilsonMovement.sufficient](WilsonMovement.lean) checks the final implication to the authors’ continuum spectral conclusion.

This proof uses the longer update directly. It supplies no short-clock two-slice Poincaré estimate. Randomizing the time or choosing the right order of magnitude cannot by itself guarantee a positive lower bound.
