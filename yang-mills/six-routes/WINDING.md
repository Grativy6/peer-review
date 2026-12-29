# A cost that cannot stay bounded

[Overview](README.md) · [Positive route](UPDATE.md) · [Verification and sources](VERIFY.md)

## 1. The question and the necessary price

Use the pure, normalized-trace SU(2) Wilson law, periodic spatial side $N\ge2$ and positive fine time spacing $a$. The temporal state is the stationary ground-state process. Let $T$ be its normalized physical transfer, $\omega$ the unit vacuum, and $\beta>0$ the plaquette coupling. The centered subspace is orthogonal to $\omega$.

For a nonzero centered $v$, put $u=T^k v$, $N_k=\|u\|^2$ and $r_k=\operatorname{Re}\langle u,Tu\rangle$. The earlier [two-route comparison](https://github.com/Grativy6/peer-review/blob/410c4cce6ef94223198782a8e3854186979e3e97/yang-mills/the-other-triangle/PROOF.md) gives $r_k\le\beta C N_k/(1+\beta C)$ when its conditions hold. At fixed cutoff one has $0<r_k<N_k$. The heat transfer is injective, the kernel of the generator is the vacuum line and equality in contraction in this pairing would force a fixed vector. Thus for a nonnegative price the scalar inequality is equivalent to

$$
a\beta C\ge L_k,\qquad L_k=\frac{a r_k}{N_k-r_k}.
$$

This is a lower bound on the actual variance-over-gradient cost of the specified pair function. It need not equal that cost. The number $L_k$ is well-defined without any auxiliary gradient hypotheses. [LateFloor](LateFloor.lean) proves this distinction and [Obstruction](Obstruction.lean) connects it to the exact predicate PairScale.Certified.

For $c_j=\operatorname{Re}\langle v,T^jv\rangle$ the ratios $c_{j+1}/c_j$ increase by log convexity. In particular $r_k/N_k\ge c_1/c_0$ for every $k$. This includes $k=\lceil1/a\rceil$, the preparation time from the public test. If $\beta(c_0-c_1)\le K c_0$, it follows that $L_k\ge a\beta/K-a$.

## 2. The part supplied by the authors

[Shabir, Gunara and Faizal, Appendix U, (U.174)–(U.180)](https://arxiv.org/pdf/2612.30552v1#page=502) use three half-traces of windings $A,B,AB$. They compare $AB$ with $BA$ by sweeping a whole torus square, then use an SU(2) trace identity to lower-bound the variance of one of those probes. This step needs the accumulated area error to be sufficiently small. They exhibit $\beta=N^6$, $a=b/\sqrt N$. Their limitation about local tests is important.

We reuse the authors' [revision 146 release](https://github.com/aslone186/yang-mills-mass-gap-lean/releases/tag/v1.0.0). The pressure comparison in WilsonPressureBound and translation argument in Winding146 give, in the stationary pair law $Q$ of adjacent slices $X,Y$,

$$
\mathbb E_Q\,w(X_eY_e^{-1})\le3S/\beta,\qquad
w(g)=1-\operatorname{ReTr}(g)/2 ,
$$

for every link $e$. Here $S$ is their shellConstant 8, independent of the side and coupling. Their WindingUniform already uses a pressure secant to avoid a logarithmic loss. Their CenterWordWindows supplies the spectral exclusion for a charged state. These are inputs to our work.

## 3. Six routes in four dimensions

Use the three positive winding holonomies $A,B,C_0$ based at a common spatial vertex. The third route is labelled C in the experiment. The comparison constant $C$ is separate. Take

$$
W=(1,A,B,C_0,AB,AC_0),\qquad
F_{ij}(x)=\tfrac12\operatorname{ReTr}(W_i(x)W_j(x)^{-1}).
$$

The first columns of these six SU(2) matrices are unit vectors in $\mathbb C^2$ viewed as a real four-dimensional space. Their real inner products are exactly $F_{ij}$. For six unit vectors $u_i$ let $P=\sum_i u_i u_i^\top$. The squared Frobenius norm of $P-\tfrac32 I$ is nonnegative. Since $\operatorname{tr}P=6$,

$$
\sum_{i,j} F_{ij}^2=\operatorname{tr}(P^2)\ge9,\qquad
\sum_{i<j}F_{ij}^2\ge3/2 .
$$

This is the classical Welch bound, specialized and proved directly in [SixFrame](SixFrame.lean). It holds configuration by configuration. Integrate first. With fifteen choices, one **fixed pair** has mean square at least $1/10$. The proof would fail if the indices could change after looking at each sample.

All the routes transform by the same conjugation at the basepoint. Each $F_{ij}$ is gauge invariant. Multiply all links across one coordinate seam by the central element $-I$. Each route has a three-bit response to these flips. In the order above they are $000,100,010,001,110,101$. Distinct indices differ on some seam. Flipping that seam negates $F_{ij}$ and preserves the vacuum law. The mean is zero, so the mean square is the variance. [SixRoutes](SixRoutes.lean) and [TorusTrial](TorusTrial.lean) establish the exact transport and centering.

For the finite control take $A=i$, $B=j$, $C_0=k$ as unit quaternions. The three original half-traces vanish but $C_0=AB$ and $F_{C_0,AB}=1$. These holonomies can be placed on separate directional links at the basepoint, with all other links identity. This is a nonflat configuration. It is outside the geometric motivation for the three-trace bound and does not contradict the paper.

## 4. Cost on a real Wilson step

The authors' first-column distance is bi-invariant, and its square for a single link averaged across two slices is at most $6S/\beta$. Use its $L^2(Q)$ triangle inequality along repeated products. Comparing any two of our routes uses at most $4N$ links counting repetitions. No independence between links is needed. The half-trace is Lipschitz with constant one, giving

$$
\mathbb E_Q|F_{ij}(X)-F_{ij}(Y)|^2\le 96N^2 S/\beta.
$$

For the selected pair the left side is twice the loss $c_0-c_1$. Divide by the lower variance to obtain

$$
1-c_1/c_0\le 480N^2 S/\beta .
$$

[Travel](Travel.lean), [TorusTrial](TorusTrial.lean) and [SameStep](SameStep.lean) prove this on the authors' actual slice, including the ground-state isometry to physical Haar coordinates. [LateFloor](LateFloor.lean) therefore implies

$$
L_k\ge a\beta/(480 N^2 S)-a .
$$

The norm of the full centered transfer is at least the selected Rayleigh quotient. When $480 N^2 S/\beta\le1/2$, the positive spectral edge of its physical generator is at most $960 N^2 S/(a\beta)$ by $-\log(1-u)\le2u$. This [energy statement](Edge.lean) and the price use the same transfer.

## 5. A scale choice

Let $n$ be an integer and set $N=n^2$, $\beta=n^6$, $a=1/n$. The side in physical units is $Na=n$. For any $n\ge2$ the selected test costs at least $n/(480 S)-1/n$ in scaled units. [Numbers](Numbers.lean) proves $0<S\le124$ by bounding the shell series with a geometric majorant. For $n\ge120000$, round the constants outward and obtain on the same system

$$
a\beta C\ge n/60000-1/n,\qquad
0\le\inf\sigma_+(H)\le120000/n .
$$

The large threshold is only a convenient explicit range. This $\beta=N^3$ need not make the earlier sweep error $O(N^4/\beta)$ small. The frame argument never uses that error. [SixConclusion.six_routes](SixConclusion.lean) also includes exact zero cross readings with neutral words. Its companion theorem same_routes chooses one pair of route indices on an unbounded subsequence with arbitrarily large cost and arbitrarily small edge. The paths themselves grow with the torus. A fixed pair of labels is not a fixed-support local observable.

## 6. The boundary that matters

Every elementary plaquette is fixed under every central seam change. [Blind](Blind.lean) applies the authors' word-selection result to the selected sign-changing vector. A centered time word of gauge-invariant insertions fixed under every indicated seam has zero mixed inner product with the witness under the full heat evolution and under every Borel spectral projection. This includes the elementary face words. The same statement extends to their closed linear span by continuity.

The result rules out a scale bound uniform over the unrestricted full sector. It does not say that the neutral sector has a gap or that the winding state has a local continuum limit. The proposed positive test only needs good cutoffs for each fixed matched signal. The bad subsequence of global probes does not refute that quantifier.
