# What a whole band can tell us

[Overview](README.md) · [Single-ring proof](ENERGY.md) · [Continuum endpoint](END.md) · [Exact checks](routes.py)

Here a reader gets scalar SU(2) traces on a single lattice configuration. Preserving **which pieces the walks share** changes the experiment. There is no assumption that measuring a trace physically prepares or disturbs that configuration.

## 1. Long independent pieces and the short graph

Form a graph of observed routes out of single short edges and long strands. Use a strand as a single transporter, allowing repetition and inverses in observed words. Each strand must have $k_e\ge2$ distinct exclusive marked links occurring once on that strand. All marks together must be pairwise non-cofacial. Marks cannot be used by the short graph or another strand. Intermediate marked positions must be absent from all other data.

Use the stationary spatial model of [the energy proof](ENERGY.md). Condition on the rest of the middle slice and the neighboring slices. Each strand becomes conditionally independent with density $p_e$ satisfying
$$
|p_e-1|\le\eta_e=\exp\!\left(6\beta-\frac{k_e-2}{16 n^2}\right),\quad
2n^2\ge3\pi^2\beta .
$$
This uses the [one-link contraction and endpoint calculation](https://github.com/Grativy6/peer-review/blob/6c62f917101663851d4679e0620a3c8dbc549912/yang-mills/the-quiet-grid/LINK.md#3-the-averaging-norm). Each end density minus one has Haar norm at most $e^{3\beta}$. Intermediate marked links contract centered functions by $e^{-1/(16n^2)}$. Fixed interleavings preserve Haar norm. The product estimate holds before passing to any gauge quotient.

Let $\mathcal A$ be the short graph's full orbit record under gauge changes at its vertices. For a gauge-invariant square-integrable reader $f$ of the short edges and strand transports, set $P f=\mathbb E[f\mid\mathcal A]$. Provided each $\eta_e<1$, put
$$
c=\prod_e(1-\eta_e^2),\qquad d=\sqrt{1-c}\le\sqrt{\sum_e\eta_e^2}.
$$
For the physical transfer and every integer $k\ge1$ we obtain
$$
\boxed{\ \|S^k(f-Pf)\|_2\le d\|f-Pf\|_2.\ }
$$

**Proof.** Let $F=f-Pf$, take the environment $y$ with law $Q$, strand coordinates $x$ with product Haar $H$, and conditional density $p_y$. Let $g(y)=\mathbb E[F\mid y]$. Integrating $F(x,y)$ over $H$ gives a function only of $\mathcal A$ since Haar absorbs all endpoint gauges. Its pairing with $g$ is zero by the tower property. With $c\int p_y^{-1}dH\le1$, subtract this vanishing term from the pairing of $F$ with $g$ and use Cauchy–Schwarz:
$$
\|g\|_2^4=\left|\iint \overline g F(1-c/p_y)p_y\,dH\,dQ\right|^2
\le\|F\|_2^2\|g\|_2^2(1-c).
$$
Indeed $(1-\eta_e^2)/p_e\le2-p_e$ and the reciprocal integrals multiply. The adjacent full slice is contained in $y$. Conditional expectation onto that slice gives the reversed step, equal to $S$ by reversibility. Later steps contract. This proves the claim.

If the whole graph is observed, including $\mathcal A$, let $B(k)$ and $B_0(k)$ be the largest output norms, as suprema for unit centered readers, of the whole and short records respectively. Put the norm of a trivial centered space equal to zero. Orthogonal decomposition and Cauchy–Schwarz give
$$
 B_0(k)\le B(k)\le\sqrt{B_0(k)^2+d^2}.
$$
The upper bound still holds for restricted lists. For any unit centered $f$ the absolute error in replacing its return by $\langle Pf,S^k Pf\rangle$ is at most $2d$ by self-adjointness. There is no renormalization of a near-zero projection in this assertion.

A forest of short edges carries no gauge-invariant degrees of freedom. All centered readers then vanish at positive lags if $d\to0$. This includes arbitrary nonlinear readings of one vertex-simple macroscopic contour, by taking the entire path as one strand. It also includes polynomially many sufficiently long independent strands at logarithmic running. A graph with short cycles can retain information. The rest of the proof gives a particularly strong converse example.

## 2. Every measured ring has the same perimeter

Use a spatial mesh $a$ with $s$ steps per physical length $b=sa$, $s$ a positive multiple of five. Set $L=8s$. Take a spatial torus of side at least $20s$ and use the nonwrapping chart. For the three-dimensional construction the box is $[0,s]^3$ with corners $X=(0,0,0)$ and $Y=(s,s,s)$. A base point $C=(-L,0,0)$ lies outside it. The hole is around $(0,L)$ in projection to the first two coordinates. The band satisfies
$$
L-s\le\max(|x|,|y-L|)\le L+s,\qquad -s\le z\le2s.
$$
At fixed $b$ its size and thickness are independent of the lattice resolution. Common refinements can use multiples of five, or round the parameters and obtain the same limiting geometry.

For each $j=s/5,2s/5,3s/5,4s/5$ take the following two paths, joining successive points by the indicated axial segments.

- **Into the box.** From $C$ go through $(-L,-j,0)$, $(-L,-j,j-s)$, $(0,-j,j-s)$ and $(0,-j,0)$ to $X$.
- **From the box back to C.** From $Y$ go through $(L,s,s)$, $(L,2L,s)$, $(L,2L+j,s)$, $(L,2L+j,2s-j)$, $(-L,2L+j,2s-j)$, $(-L,2L+j,s)$, $(-L,2L,s)$ and $(-L,0,s)$ to $C$.

Use any monotone path $g:X\to Y$ through the box. It has length $3s$. The entering and returning paths have lengths $L+2s$ and $7L+s$ respectively. Each concatenation is a simple closed lattice path, with length $8L+6s=70s$. Only the joining endpoints meet. A ray east from the hole crosses the northbound side once. Hence each loop winds once. Different measured paths are allowed to share parts of their journey.

There is also a spacetime version. Give the box a fourth coordinate ranging from 0 to $w$. Start at time zero, let the interior path increase monotonically to time $w$, then bring time back to zero along the outside line above $(L,s,s)$ before going north. The length becomes $70s+2w$. These are Euclidean spacetime loops, **not** instantaneous spatial observables. A physical time width can be held fixed with $aw$ fixed.

## 3. Decode a box with scalar readings

Denote the four incoming transports by $u_i$, the four outgoing ones by $v_j$. Use unit quaternions and multiply in travel order. For each interior path $g$ observe only the sixteen numbers
$$
M(g)_{ij}=\operatorname{Re}(u_i\,g\,v_j).
$$
Write $\mathcal L(g)$ for the real four-dimensional matrix of left multiplication by $g$. The rows of $A$ are the four real functionals $x\mapsto\operatorname{Re}(u_i x)$ and the columns of $B$ are $v_j$. Then $M(g)=A\mathcal L(g)B$.

The same two unknown matrices occur in every reading. Each bank has four exclusive long segments, disjoint from the box and from the other bank. At any finite mesh, conditional on all links except one exclusive link on each path, the eight exclusive factors have an absolutely continuous joint distribution relative to product Haar. This follows from the positive finite Wilson density, or its strictly positive stationary marginal. Each enters once. Four independent Haar unit vectors span $\mathbb R^4$ almost surely, by successively excluding lower-dimensional subspaces. Thus the bad event has probability zero under the actual law as well. It suffices to test invertibility of one observed matrix, since the absolute determinant is the same for all $g$.

Fix monotone prefixes $P_v:X\to v$ and suffixes $S_v:v\to Y$ for every vertex. For each positive edge $e:v\to w$, form
$$
D_e=M(P_v e S_w)\,M(P_w S_w)^{-1}
   =A\mathcal L(P_v e P_w^{-1})A^{-1}.
$$
Every path in the two matrices is monotone. Use $D_e^{-1}$ for a reversed edge. When multiplying along **any** path the intermediate $P_w$ factors cancel. For a closed path $\gamma$, take the real matrix trace and divide by four. Since $\operatorname{Tr}\mathcal L(g)=4\operatorname{Re}g$, the answer is exactly the half trace of the original local holonomy. See [Banks.lean](Banks.lean) and [Banks.v](Banks.v) for the group identities and quaternion coordinate formulas.

At most $16(|V|+|E|)$ scalar observations suffice, since $M(P_w S_w)$ can be reused. Many coincide. The local paths recovered can be arbitrarily long, multiply wound or retraced, even though all paths measured were simple.

For completeness, gauge-fix a spanning tree of the box. The remaining group elements are determined up to simultaneous conjugation. Their one-, two- and three-word traces recover the scalar coordinates, the pairwise dot products of their imaginary vectors and the oriented triple products, by quaternion multiplication. Gram data give an orthogonal identification on the span. The triples fix the orientation in rank three. In lower rank extend to an orientation-preserving transformation on the complement. Every rotation of the imaginary three-space is quaternion conjugation. Thus the trace record separates the gauge orbits. Continuity and compactness give a measurable inverse on the orbit image. This proves the assertion for bounded Borel gauge-invariant functions, and then for square-integrable ones up to null sets.

**An exceptional case really exists.** Set the exterior banks to identity. Set every positive box edge crossing a chosen layer of the coordinate sum to the quaternion $i$, with all other edges identity. Every monotone crossing uses one of those edges exactly once. Change the sign of just one of them. The measured traces are still all zero but a square crossing the cut through the changed edge and a second cut edge can switch sign. Thus probability one cannot be replaced by every configuration.

## 4. Conditioning and precision

Absolute continuity alone gives no uniform error estimate. With logarithmic running, the eight exclusive segments can be marked away from endpoints so their conditional product law is close to independent Haar by the preceding path bound. For any fixed positive determinant threshold strictly below one, independent Haar banks have positive probability to exceed it, since orthonormal choices give determinant magnitude one. Conditional success therefore has a common positive lower bound for sufficiently large grids.

If wanted, take multiple disjoint groups of four offsets among $j=2,4,\ldots,s-2$. Their long horizontal segments are separated by at least two lattice units. Condition on the environment of all marked edges at once. The qualifying events are conditionally independent. Failure in all $m$ groups is at most $(1-p)^m$ for one $p>0$. A logarithmically growing number of groups can buy any fixed polynomial failure tolerance. All paths keep the same length and band. This is optional redundancy, not required for exact almost-sure decoding.

Here is a deterministic bound on a qualifying bank. If $|\det M|\ge\delta$, the spectral norm of every inverse is at most $K=64/\delta$ since $\|M\|\le4$. If each scalar has error at most $\varepsilon$, the matrix error is at most $4\varepsilon$. For $4K\varepsilon\le1/2$, the measured inverses have norm at most $2K$. The error per ratio is at most $e=8K\varepsilon+32K^2\varepsilon$. Use the swapped ratio for the reversed edge. A threshold can also be applied to the smallest singular value of the measured matrix with a margin of $4\varepsilon$.

The common frame has condition number at most $4K$ since $\|A\|,\|B\|\le2$ and $A^{-1}=\mathcal L(g)B M(g)^{-1}$. After conjugating out $A$, each exact edge is orthogonal and each error has norm at most $4Ke$. Thus the normalized trace error for a path of length $d$ is at most $(1+4Ke)^d-1$. The cost of accuracy can grow with resolution. There is no unconditional fixed-precision theorem for arbitrary functions.

## 5. Why this ends the geometry question

The reconstruction is configuration by configuration on the nonsingular set. The same identities hold simultaneously at any finite set of observation times, hence for every joint law and normalized comparison of the recovered targets whenever defined. They do not require a change in the order of limits. A finite list of equal-time local observables can be measured in this manner by spatial loops. Spacetime insertions need the spacetime version. Each finite-cutoff correlation is preserved before taking a limit. This transports any actual limit of these data, including its failures. It does not turn an unselected mixture into a selected phase.
