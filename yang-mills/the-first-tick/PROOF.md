# From a Wilson plaquette to a clock

[Reading](README.md) · [Numbers](NUMBERS.md) · [Source and overlap checks](SOURCES.md) · [Proof coverage](MAP.md)

**Proposed hand proof for independent review.** The local Wilson-to-Gaussian comparison below is the substantive analytic claim. The kernel-checked time argument needs fixed-lag convergence as an input. No verification of this whole chain in Lean or Rocq is claimed.

## 1. Statement and conventions

Take the pure four-dimensional SU(2) Wilson action with one copy of each unoriented elementary square, normalized Haar probability per positive link, and
$$
X_p=1-\tfrac12\operatorname{Re}\operatorname{Tr} U_p,\qquad
B_p=\beta X_p,\qquad d\mathbb P=Z^{-1}\exp(-\sum_p B_p)\,dU.
$$
The gauge field lives on a periodic spatial cube of side $N$ in lattice units. Use the time-stationary ground-state transfer, i.e. take the periodic temporal extent to infinity at each fixed $(N,\beta)$ first. Let $p$ be an elementary spatial 12-plaquette and write
$$
C(k)=\operatorname{Cov}(B_p,B_{p+ke_0}),\qquad R(k)=C(k)/C(0),\qquad k=0,1,\ldots
$$
The centering and division by the variance give exactly the same $R$ for the half trace itself. This is an autocorrelation of one bare spatial square. No claim about the time history of a single configuration is intended.

Put $n=\lfloor\beta^{1/24}\rfloor$. For $\beta$ sufficiently large and $N\ge 2n$ the proposed estimate is
$$
\sup_{k\ge0}|R(k)-M(k)|\ \le\ C_*\,(\log\beta)^2/\sqrt n,\quad
M(k)=4Q(k)^2,
$$
where $C_*$ is independent of $N,\beta,k$ and
$$
Q(k)=\int_{[-\pi,\pi]^4} \cos(k\theta_0)
\frac{w_1+w_2}{\sum_{j=0}^3 w_j}\,\frac{d^4\theta}{(2\pi)^4},
\qquad w_j=2-2\cos\theta_j.
$$
An isolated zero of the denominator is irrelevant to the integral. The rate is very weak. It supplies no useful numerical onset for this asymptotic. In particular the following numbers are **limiting values**, not error bars at a practical coupling.

The argument uses Toru Tanaka’s open-tile strategy and choice of scale, with earlier axial-gauge precedents in Sourav Chatterjee. We supply a two-sided comparison for clipped first and second moments, control the discarded tails by disseminating a weakened face, and extend to moving lags by positivity. The construction of the estimate is given here so that the reader need not assume any external proof package is correct.

## 2. Control a single large face before cutting up the torus

Work first on a periodic four-torus of arbitrary side lengths at least $2n$, volume $V$. We claim
$$
\mathbb E e^{B_p/2}\le C\beta^6. \tag{1}
$$
The insertion weakens one face coupling to $\beta/2$. Spread this change over all translates in one coordinate at a time. At any stage, before spreading along a new coordinate, all affected faces have the same base coordinate along it. Let $L$ be the length in that direction.

Here are details of the transfer argument. Integrate links in the transfer direction between two slices. Their integration imposes the orthogonal projection to the spatial gauge-invariant sector by averaging over gauge transformations on one end. On that sector the usual positive transfer $T$ has two equal spatial half-weights and a product of temporal factors. With unit-quaternion coordinates each kinetic factor is $e^{b(x\cdot y-1)}$ for $b\ge0$, positive semidefinite by the tensor power series. This persists with different couplings for different links. Simultaneous endpoint gauge transformations preserve each dot product. Hence the projection commutes with both the ordinary and modified kernels. These are positive trace-class operators at fixed spatial size, for instance by the absolutely summable positive feature expansion with bounded half-weights.

If the altered faces contain the chosen direction, the change replaces one kinetic layer by a positive operator $T'$. The once-changed trace is $\operatorname{Tr}(T^{L-1}T')$. Changing all layers gives $\operatorname{Tr}((T')^L)$. If the faces are transverse, their alteration is multiplication by a positive gauge-invariant function $D$ on one slice. Now take $T'=T^{1/2}DT^{1/2}$. Trace cyclicity gives the same two formulas. Unchanged couplings in this argument are the original isotropic ones. Every modified face in a given application has the same orientation.

Schatten Hölder therefore bounds the once-changed partition ratio by the fully spread ratio to the power $1/L$. Iterate along the four axes. This needs no dyadic side length. The final numerator is at most one since the modified action stays nonnegative. For the original denominator, restrict every link to a radius $\beta^{-1/2}$ ball around identity. There are $4V$ links, each ball has mass at least $c\beta^{-3/2}$, and each face costs at most a constant there. Thus $Z\ge e^{-CV}\beta^{-6V}$, proving (1).

For $D_0=64\log\beta$ let $b_p=\min(B_p,D_0)$. Since $B_p\le 2\beta$, (1), the union bound and Markov's inequality show that clipping changes any mean or two-face product expectation by $O(\beta^{-24})$, uniformly in separation. This step is what permits an upper bound in the presence of rare large defects.

## 3. One open tile with small relative entropy

Tile each axis by intervals of between $n$ and $2n$ vertices. Use internal links and faces only in each rectangular tile. Retain crossing links with independent Haar law in the comparison measure $\mathbb Q$. Each tile has its own normalized open Wilson law. Denote their partition functions by $Z_j$ and the number of tiles by $J$. Then
$$
D_{\rm KL}(\mathbb P\|\mathbb Q)
=\log\big(\prod_j Z_j/Z\big)-\mathbb E_{\mathbb P} S_{\rm crossing}
\le C J n^3\log\beta . \tag{2}
$$
The inequality follows from the boundary estimate in §4. Relative entropy against a product dominates the sum of the marginal relative entropies, by the chain rule and convexity. One tile therefore has marginal entropy at most $C n^3\log\beta$ relative to its open law. Translational invariance of the **periodic** measure permits estimating correlations by averages over internal positions of that tile, even though the comparison law has boundaries.

## 4. Open box comparison and the boundary price

Work in any one such tile. Fix the coordinate tree from the lower corner, using coordinates in a fixed order. Haar invariance lets us set tree links to identity and leaves product Haar on non-tree links prior to weighting. One can integrate the tree edge variables first and translate all other links by the resulting endpoint transformations. For several tiles the cross links remain conditionally product Haar under the same change of variables.

An off-tree link in this gauge is an ordered product of conjugates of at most $8n$ plaquettes and their inverses. Append the edge to the canonical path to its starting point. Commute that final step back across the later coordinate blocks into its ordered place. Each swap uses one face and the total number of swaps is at most the sum of those block lengths. Left and right unit multiplication preserve chordal distance.

Let $C$ be the linear curl on the remaining real edge variables, one copy for each of three colors, with tree values zero. The same path argument by linearization gives an inverse on its image. Thus $C$ has full column rank, $\|C\|\le C_0$ by bounded incidence, and each edge coordinate can be written as a signed sum of at most $8n$ curl coordinates. Write $\gamma$ for the normalized centered Gaussian density proportional to $\exp(-\|Cy\|^2/2)$ in the off-tree variables. Its curl is standard Gaussian on the image with covariance the orthogonal projection. Each edge coordinate has variance $O(n^2)$ even by the crude sum bound. The full edge covariance has operator norm $O(n^6)$ by its trace and smallest eigenvalue bounded below by a positive absolute constant.

On the good event $B_p\le\beta^{1/4}$ for every internal face, write the links in unit-quaternion coordinates
$$
U_e=(\sqrt{1-|y_e|^2/\beta},\,y_e/\sqrt\beta).
$$
Indeed $|U_p-1|^2=2X_p$, so the tree estimate gives $|y_e|=O(n\beta^{1/8})$. Taylor expansion of the four unit factors, including inverses, gives
$$
\left|\sqrt\beta(U_p-1)-(0,(Cy)_p)\right|\le C n^2\beta^{-1/4}.
$$
The scaled face norm is $O(\beta^{1/8})$. Consequently
$$
\left|B_p-\tfrac12\|(Cy)_p\|^2\right|\le C n^2\beta^{-1/8}\le C/n.
$$
Here the outer bars mean absolute error. There are $O(n^4)$ faces. The Haar chart density per edge is $c\beta^{-3/2}(1-|y_e|^2/\beta)^{-1/2}$, whose nonconstant log factors sum to $O(n^6\beta^{-3/4})$. The unnormalized open law in the chart on this event is thus between $e^{\pm C n^3}$ times $A_j\gamma$, where $A_j$ collects the constant Jacobian and Gaussian integral. No determinant limit is needed. The covariance lower bound gives $A_j\ge\exp(-C n^4\log\beta)$.

For a lower bound on the good chart mass, constrain all non-tree edges touching the tile boundary to have each $y$-coordinate at most $n^{-10}$ in absolute value. There are $O(n^3)$ such coordinates. Their Gaussian marginal covariance eigenvalues lie between $c$ and $C n^6$. Integrating its density on that box costs at most $C n^3\log n$ in negative log probability. Condition **on those boundary coordinates**. The conditional mean vector has norm at most $C n^6 n^{3/2}n^{-10}=o(1)$ by Gaussian regression and the inverse marginal bound. Conditional coordinate variances cannot increase. A union bound gives conditional probability at least $1/2$ that all remaining $|y_e|\le c_1\beta^{1/8}$ for a fixed sufficiently small $c_1>0$. This implies the good event by the triangle inequality on each four-link product. In particular this proof never subtracts a rare-event probability from an even smaller one.

The unnormalized bad mass is at most $\exp(-\beta^{1/4})$. Because $n^4\log\beta=o(\beta^{1/4})$, the good comparison and lower box bound give
$$
A_j e^{-C n^3\log\beta}\le Z_j\le A_j e^{C n^3},
\qquad \mathbb Q_j(\mathrm{bad})\le e^{-c\beta^{1/4}}
$$
for sufficiently large $\beta$. The boundary restriction inside the good chart has probability at least $\exp(-C n^3\log\beta)$ in each open tile. Independently restrict cross links to a fixed multiple of $\beta^{-1/2}$ from identity in these gauges. Every crossing face now has bounded action, since its internal edges are tree edges or boundary edges. At most $C J n^3$ links and faces cross tile boundaries. Multiplying these lower estimates proves the partition ratio used in (2).

## 5. Compare means and products in both directions

On the tile from (2) fix $0\le k\le\lfloor\sqrt n\rfloor$. Use all $m\asymp n^4$ pairs of spatial 12-faces at axial separation $k$ contained in the tile. Take $F$ to be the empirical average of the clipped products $b_p b_{p+k}$ or of the first factors $b_p$. The zero-lag case uses squares. Define $G$ by the identical rule on the Gaussian curl with $b_p$ replaced by $\min(|(Cy)_p|^2/2,D_0)$.

On the good event $|F-G|\le C D_0/n$. For independent standard Gaussian coordinates on the curl image, $G$ is Lipschitz with constant $L\le C D_0^{3/2}/n^2$. Each clipped squared norm divided by two has Lipschitz constant $\sqrt{2D_0}$, and each face occurs in at most two slots of the pairs. Cauchy–Schwarz on the resulting sum gives the factor $1/\sqrt m$. Independence between face values is unnecessary.

For clarity, the Gaussian exponential bound is $\log\mathbb E_\gamma\exp(t(G-\mathbb E_\gamma G))\le\pi^2t^2 L^2/8$. Jensen first subtracts an independent copy. Connect the copies by a quarter-circle rotation in the product Gaussian space. Along the arc the position and derivative are independent standard Gaussians. Jensen in the angle and the scalar Gaussian moment generating function give the bound, by smooth approximation for Lipschitz functions.

Let $t=n^{7/2}/\log\beta$. By the chart comparison, on the good part the exponential moment under $\mathbb Q_j$ of either sign of $t(F-\mathbb E_\gamma G)$ is at most
$$
\exp(Cn^3\log\beta+C tD_0/n+C t^2 L^2).
$$
On the bad part the contribution is at most $\exp(tD_0^2-c\beta^{1/4})$, which tends to zero. Apply the entropy inequality $\mathbb E_{\mathbb P_j}h\le D_{\rm KL}(\mathbb P_j\|\mathbb Q_j)+\log\mathbb E_{\mathbb Q_j}e^h$ to both signs and divide by $t$. This gives
$$
|\mathbb E_{\mathbb P_j}F-\mathbb E_\gamma G|
\le C(\log\beta)^2/\sqrt n.
$$
Gaussian clipping is harmless at this order by the one-face covariance bound $I$ and a Gaussian tail. Remove actual clipping by §2. The same argument for first moments makes the actual mean bounded independently of volume. The following projection comparison handles possible variation of the local Gaussian means across the open tile.

## 6. Compute the limit profile

Use one color. Compare open curls with periodic curls on the **same tile dimensions**. Let $P_o,P_t$ be orthogonal projections onto those two curl spaces. For restriction $D$ to internal faces, the open space equals the restriction of the periodic one. Indeed one can extend an open edge assignment arbitrarily to crossing edges, and a tree gauge changes no curl. Hence
$$
0\le P_o-DP_tD^*,\qquad
\operatorname{tr}(P_o-DP_tD^*)\le\#\{\text{omitted faces}\}=O(n^3).
$$
The first inequality uses that the compression is a contraction with range in the open space. In the second, the open rank is at most the periodic rank and every removed diagonal is at most one. Each entry of the positive difference is bounded in absolute value by half the sum of its two diagonal entries. The averaged error at our selected entries is $O(1/n)$, including the needed diagonals.

For three independent colors, let $q_{ij}$ be the one-color face covariance. Wick's formula gives mean $3 q_{ii}/2$ and product expectation $9 q_{ii}q_{jj}/4+3 q_{ij}^2/2$. All entries have magnitude at most one, so replacing the open moments by the periodic ones costs $O(1/n)$ in the average.

Fourier transforming the periodic curl at a nonzero frequency gives the map $v\mapsto w\wedge v$ with components $w_j=e^{i\theta_j}-1$ here. The projection onto its image is exterior multiplication followed in operator notation by contraction on the right, divided by $|w|^2$. Its 12 diagonal is $(|w_1|^2+|w_2|^2)/|w|^2$. At zero frequency the projection is zero. This gives the Riemann sum for $Q(k)$ in §1, where the earlier real weights are the squared moduli. Away from the frequency origin the gradient of the integrand is bounded by $C(k+1/|\theta|)$ in periodic coordinates. The cells touching or within $O(1/n)$ of the origin have total volume $O(n^{-4})$. On the others, sum the gradient bound times the cell diameter by distance shells to get error $O((k+1)/n)$. This works on the rectangular tiles.

At lag zero symmetry gives $Q(0)=1/2$. Combining the estimates and subtracting the squared mean gives, uniformly in this window,
$$
\mathbb E B_p=\tfrac34+O(e_\beta),\qquad
C(k)=\tfrac32 Q(k)^2+O(e_\beta),\qquad
e_\beta=(\log\beta)^2/\sqrt n.
$$
Thus $C(0)\to3/8$ and is eventually at least $3/16$. Normalizing yields $R(k)=M(k)+O(e_\beta)$.

## 7. From periodic time to every physical lag

At fixed $\beta,N$, the positive continuous Wilson kernel on the compact slice is positivity improving before gauge restriction. Its leading eigenvalue is simple with invariant ground vector. The physical restriction retains that vector. Periodic-time traces for bounded spatial plaquette insertions converge to the stationary vacuum matrix elements as temporal extent tends to infinity. One can see this by decomposing the long exterior power into its leading projector and a trace-norm remainder after normalization. The preceding bounds are independent of time extent, so the short-window estimates survive. Do not extrapolate the decreasing half-line estimate around a periodic time circle.

On the infinite cylinder the centered unit-vector return is a moment of a probability measure on $[0,1]$ by the positive transfer spectrum. Hence $R$ is nonnegative and nonincreasing. The [integral calculation](NUMBERS.md) shows the same for $M$ and $M(k)\le16/(9(k+1)^2)$. At $K=\lfloor\sqrt n\rfloor$ both tails are bounded by $M(K)+O(e_\beta)$. Alternatively, at fixed nonzero spatial frequency the Fourier multiplier decreases by at most one as the time angle runs from zero to $\pi$. Integration by parts gives $|Q(k)|\le1/(\pi k)$ for $k\ge1$. This proves the all-lag absolute comparison in §1. For any joint sequence $\beta\to\infty$, $N\ge2n$, $k\to\infty$, we obtain $R(k)\to0$.

For $a\downarrow0$ and fixed physical $t>0$, take $k=\lceil t/a\rceil$. With $a$ the actual duration per tick this proves the asserted zero under the hypotheses of §1, without a prescribed relationship between $a$ and $\beta$ beyond the scale conditions. A fixed physical spatial size with logarithmic running, or a growing one, meets the side bound eventually. Noninteger times can also be squeezed between adjacent ticks.

## 8. Back to the four loops

In the notation of [Four Long Loops](https://github.com/Grativy6/peer-review/blob/6c62f917101663851d4679e0620a3c8dbc549912/yang-mills/four-long-loops/PROOF.md#positive-time-replacement), let the number of heights equal the route length parameter $L$. The previous estimate gives
$$
\|F^\circ-P^\circ\|_2^2\le4096/L+3969(4\beta/(1+4\beta))^{4\lfloor(L-2)/2\rfloor}.
$$
Here $F$ is the scaled stack and $P$ the elementary half trace. Take $N\ge2L+4$, $\beta\to\infty$ and $\beta=O(\log L)$. Since $\|P^\circ\|_2\asymp1/\beta$, the relative error vanishes. For any contraction $T$, the returns of two normalized vectors $f,g$ differ by at most $4\|f-g\|/\|f\|$ where $f,g$ on the right denote the unnormalized inputs. This estimate is independent of the power of the transfer. The entire normalized stack return thus has the same limiting profile. This part uses the previous hand estimate. A single product of four traces by itself does not have that same-time relative guarantee.
