# Two quiet bells on a Wilson lattice

**Question under audit.** Is there a fixed positive lower bound, in units of the mesh, on the best pooled response of at least one combination in every nonflat centered plane at the end of a heat block?

**Verdict · refuted** for arbitrary centered input pairs, by the hand construction below. This quantifier is stronger than the one in [All at Once](https://github.com/Grativy6/peer-review/blob/9186c132cbd5945b0f3e5dcc059d049a46eb5cfc/yang-mills/all-at-once/LatePair.lean#L36). Whether the *selected winners* admit a lower bound remains open.

## Claim

At a fixed site of the [Wilson family](https://github.com/Grativy6/peer-review/blob/9186c132cbd5945b0f3e5dcc059d049a46eb5cfc/yang-mills/the-long-clock/WilsonRun.lean#L28) take an even side $L\ge4$, $m=L^3/8$, and any positive integer block length $k$. Set $P=T^k$. For every $\epsilon>0$ there is a two-dimensional complex plane of centered inputs on which $\|Pu\|\le\epsilon\|u\|$. Its image remains two-dimensional. For every nonzero vector $v$ in that image, writing $v=\Omega F$,

$$
\sup_{h,\phi}\frac{\sum_j|\mathbb E_\rho[\phi_j(X)(F(X)-F(h_jX))]|^2}{\|v\|^2}
\le\frac{128}{m}.
$$

Here $\rho=w\nu$, $w=\Omega^2$, $\nu$ is product Haar probability, and $h_j$ is any **fixed** left rotation of link $j$ alone. Even measurable masks bounded in modulus by one with access to the entire configuration obey the bound. Each link is counted once. Rotations selected after seeing the configuration are outside this claim.

## 1. Build many independent dials under the reference measure

Take all $xy$ squares whose base has even $x,y$. Split them into two batches by the parity of $z$. Each batch has $m$ squares, using $4m$ links. No link appears twice. The two horizontal edges have even starting $x$ and occupy the two rows of one cell. The two vertical edges have even starting $y$ and occupy the two columns of that cell. This tiles each layer, including its last row and column.

Under $\nu$, the ordered product around each square is Haar on SU(2), by conditioning on three of its four links. Edge disjointness gives independence. Under a gauge transformation the product changes by conjugation. Its half trace is real and gauge invariant. With SU(2) viewed as unit quaternions, multiplication preserves round probability on the three-sphere, so this is Haar probability. Half trace is the real coordinate. Its distribution is continuous and strictly increasing on its support because level slices have surface measure zero and every open band has positive measure. Its cumulative distribution evaluated at that coordinate is a uniform dial on $[0,1]$. Denote the $2m$ dials by $U$.

## 2. Why the interacting vacuum does not invalidate the construction

We use independence only under $\nu$. Here is the needed averaging argument. For each integrable, possibly signed or complex, test $q$ on configurations, push $q\,d\nu$ forward by $U$. Its density $r$ against Lebesgue probability exists by absolute continuity and the pushforward is an $L^1$ contraction. For integer $N$, let $E_Nr$ be the cell averages on the regular mesh of side $1/N$. For any measurable $H_N$ bounded by one on the unit cube, the error in

$$
\int q(X) H_N(\{NU(X)\})\,d\nu(X)
\simeq \left(\int q\,d\nu\right)\left(\int H_N\,du\right)
$$

is at most $\|r-E_Nr\|_1$. Each cell covers the phase cube exactly once, up to boundaries of measure zero. The estimate follows by subtracting the cell averages. This error tends to zero, first for continuous densities by uniform continuity, then in $L^1$ by approximation and contraction. A finite net gives uniform convergence over any compact family of $L^1$ densities.

At this fixed site $w$ is continuous, positive, and normalized. Its left translates form a compact family in the uniform norm by compactness and continuity. Apply the estimate to all these translates. By a change of variables this controls every fixed link rotation at once. Neither the required frequency nor any bounds on $w$ need be uniform in the site.

## 3. The signals

Set $p=1-2^{-1/m}<(\log 2)/m<3/(4m)$. Use continuous periodic bumps $b_N$ taking values in $[0,1]$ and approaching the indicator of an interval of length $p$ in $L^1$ on the circle. For each square $s$ use $B_s=b_N(NU_s)$ and for each batch use the soft union

$$
A=1-\prod_{s\text{ in batch}}(1-B_s).
$$

Center the two batch signals under $\rho$, calling the results $F_1,F_2$. They are continuous gauge-invariant real functions. Multiplying by $\Omega$ gives centered physical vectors. At fixed $m$ the cube integrals of the two unions and their products approach the moments of two independent fair bits. This follows by a telescoping product bound on the smoothing error and $(1-p)^m=1/2$. Step 2 transfers these moments to $\rho$. Hence the centered Gram matrix tends to $I/4$ and can be taken above $3I/16$. Each original centered signal has normalized fourth moment tending to one. The vectors $\Omega F_i$ tend weakly to zero as $N$ grows by step 2 with $q$ equal to $\Omega$ times any conjugated $L^2$ test.

A change at an active link affects just one bump. The product of the other factors is at most one. Uniformly over rotations,

$$
\mathbb E_\rho |F_i(X)-F_i(h_jX)|\le
\mathbb E_\rho[B_s(X)+B_s(h_jX)]\le 3/(2m)
$$

for sufficiently large $N$, since each expectation approaches $p$. Other links make zero change. Thus for $F=\alpha F_1+\beta F_2$ the sum of squared responses is at most
$4m(3/(2m))^2(|\alpha|^2+|\beta|^2)$. Dividing by the Gram bound gives $48/m$. This holds simultaneously for all coefficients and all masks. In particular, the obstruction is present before imposing any same-color restriction.

## 4. Actual heat outputs

The fixed-site Wilson step on the full gauge-invariant sector is compact, self-adjoint and injective, fixes the vacuum, and has continuous output profiles. See the [source audit](AUDIT.md). Restrict to the invariant vacuum complement. Choose a number $0<\delta<1$ with $\delta^k\le\epsilon$. Remove the finitely many eigendirections of $T$ with eigenvalue magnitude above $\delta$. The weakly null pair loses vanishing norm to this finite-dimensional projection.

On the remaining spectral subspace $P$ is injective and self-adjoint, so its range is dense there by the kernel and range orthogonality identity. Approximate both projected vectors by images $P u_i$ with the $u_i$ in that same subspace. Alternatively truncate their spectral expansions to finitely many nonzero eigenvalues and divide each retained coefficient by its $k$th power. The preimages can be large. The step smooths, so the endpoints have continuous profiles. This approximation argument makes no fourth-moment assertion about the approximated endpoints.

Here are explicit error budgets. If each original profile is perturbed by at most $\eta$ in $L^2(\rho)$ then, for $|\alpha|^2+|\beta|^2=1$, the combined error is at most $\sqrt2\eta$. For every choice of rotations and masks the change in the response vector has Euclidean norm at most

$$
\sqrt{3L^3}\left(1+\sqrt{\max w/\min w}\right)\sqrt2\eta.
$$

This follows from the triangle inequality, Cauchy–Schwarz and Haar invariance on the translated term. Choose $\sqrt2\eta < \sqrt{3/16}-\sqrt{1/8}$ and the last display below $1/\sqrt m$. Both choices are possible at the fixed site. Then every combined output has squared norm at least $1/8$ and response norm at most $3/\sqrt m+1/\sqrt m$. This proves $128/m$ and independence. The preimage plane is centered and contracts by at most $\epsilon$. Taking an orthonormal basis there gives unit inputs with the identical output span.

## 5. Size of the obstruction

With mesh $a=A/2^\ell$ and side $L=(v+2)2^\ell$, the best pooled ratio divided by $a$ on this plane is at most

$$
\frac{1024}{aL^3}=\frac{1024}{A(v+2)^3\,4^\ell}.
$$

It tends to zero even at the smallest allowed volume parameter as the lattice is refined. The plane is chosen separately at each site. No matching to a single continuum pair is asserted.

[Lean](Rare.lean) checks the individual charge estimate, disjoint-batch arithmetic with weaker constants $2/m$ and $1/8$, and the scale conversion. Sections 1–4, including realization by heat outputs, are a hand proof. No computation is needed for the asymptotic argument.

**Why the winner restriction matters.** These directions can die as fast as we like. Their area loss is large, although the proposed measurement can give a tiny lower certificate for it. They defeat a claim about all planes. They do not supply a pair of selected late winners or a failure of the Wilson gap.
