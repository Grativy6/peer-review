# Three readings and four

[Overview](README.md) · [Positive return](RETURN.md) · [Proof map](MAP.md)

## Model and geometry

Write $\tau(g)=\operatorname{Re}\operatorname{Tr}(g)/2$. Identify SU(2) with the unit sphere in the quaternions, so $\tau$ is the scalar coordinate. We multiply factors in travel order. Use the unmodified Wilson action with weight proportional to $\exp(\beta \sum_f\tau(U_f))$, each elementary face once. In temporal gauge one temporal face contributes $\beta x\cdot y$ for corresponding links on adjacent slices.

Let $L\ge6$, $M\ge1$, $N\ge\max(L+4,2M+4)$ on a periodic cubic spatial lattice. In the plane of height zero label the unit square's corners $O=(0,0), A=(1,0), B=(0,1), C=(1,1)$. The target is the scalar trace $P$ of the plaquette. At each spatial height $h=2,4,\ldots,2M$ build the following routes, all in one **time** slice. A subscript $h$ means the point is raised to that height.

- $a$ goes from $(-L,-L,h)$ east to $(0,-L,h)$, north to $O_h$, then down to $O$. Route $b$ goes east to $(1,-L,h)$, north to $A_h$, then down to $A$.
- $c$ goes from $O$ up to $O_h$, west to $(-L,0,h)$, then south to the start. Route $d$ goes from $B$ up to $B_h$, west to $(-L,1,h)$, then south to the start.
- $p$ goes from $A$ to $O$, $u$ from $O$ to $B$, and $v$ from $A$ through $C$ to $B$.

The four closed words are $aud,bvd,ac,bpc$. Cancel the immediate descent and ascent in $ac$. Define

$$
X=aud,\quad Y=bvd,\quad Z=d^{-1}u^{-1}c,\quad H=d^{-1}v^{-1}pu d.
$$

Thus the words are $X,Y,XZ,YHZ$. The product $Y X^{-1}(XZ)(YHZ)^{-1}$ is $b(vu^{-1}p^{-1})b^{-1}$. Both this product and $H$ have trace $P$ by cyclicity and invariance under inversion. The base point is shared. The calculation uses inverses and order, as verified by the paired **routes** lemmas.

## Which links can be randomized?

Set $k=\lfloor(L-2)/2\rfloor$. Mark these positive edges at each height for $0\le j<k$, writing their starting coordinates.

| Route | Direction | Start |
|---|---|---|
| $a$ | north | $(0,-2-2j,h)$ |
| $b$ | north | $(1,-3-2j,h)$ |
| $c$ | east | $(-2-2j,0,h)$ |

The last family is traversed backwards. The two lines of northward edges are staggered. No eastward mark has an endpoint on either line. Different heights are at least two steps apart including through the periodic boundary. No elementary plaquette contains two marks. The buffers in $N$ avoid extra coincidences at wraparound. Importantly, $d$ and the corner edges are unmarked.

Use a stationary three-slice segment with the marks in the middle. Condition on all links except those marks. The endpoint vacuum factors are fixed. Each mark belongs to four spatial faces and interacts with the two adjacent time slices. Product Haar measure and the absence of common faces give **conditional** independence, with each conditional law

$$
d\lambda(x)=Z_0^{-1}\exp(\kappa\,e\cdot x)\,dx,\qquad 0\le\kappa\le6\beta,\quad |e|=1 .
$$

Here $dx$ is Haar probability. Multiplication and inversion by known unit quaternions act by real orthogonal maps. The three variables $X,Y,Z$ therefore depend on disjoint sets of marks and $H$ is fixed. This remains true simultaneously at every selected height. Independence of the surrounding gauge field was never assumed.

## One-link moments

With $t=e\cdot x$, its density is proportional to $e^{\kappa t}\sqrt{1-t^2}$ on $[-1,1]$. Denote $\rho=\mathbb E t$ and $B_0=\mathbb E(1-t^2)$. The integral of the derivative of $e^{\kappa t}(1-t^2)^{3/2}$ gives $3\rho=\kappa B_0$. Symmetry gives $\rho\ge0$ and $B_0\le1-\rho^2\le2(1-\rho)$. Hence

$$
\rho\le r=\frac{4\beta}{1+4\beta}.
$$

The second moment matrix is $(1-q)I/4+qee^\top$, where $q=(4\mathbb E t^2-1)/3$. Integrating the derivative after multiplying the preceding expression by $t$ gives $3q=\kappa\mathbb E[t(1-t^2)]$. Thus $q=\rho h$ where $h$ is the mean of $t$ with one extra factor $1-t^2$ in the density. The same calculation with power $5/2$ gives $5h=\kappa\mathbb E_h(1-t^2)$ and $0\le h\le r$. At zero tilt the moments are isotropic. In particular $0\le q\le r^2$.

These second moments are exactly those of a mixture of uniform rotation and a fixed direction of weight $q$. Use this representation **only for homogeneous quadratics**. For a product of independent rotations the polynomial is quadratic in each factor separately. If one comparison factor is uniform, the product is uniform. Thus any of our three paths has a second-moment parameter at most $r^{2k}$. Known intervening rotations and inversions preserve this statement.

## What every triple loses

For arbitrary nonlinear post-processing use the full conditional density. Choose the least positive integer $n$ with $2n^2\ge3\pi^2\beta$. By the [earlier one-link contraction and endpoint argument](https://github.com/Grativy6/peer-review/blob/aa4f094af3e18356d7914754a7a524329b8aca6d/yang-mills/the-quiet-grid/LINK.md#3-the-averaging-norm) each path has density within

$$
\eta=\exp(6\beta-(k-2)/(16n^2))
$$

of one with respect to Haar, uniformly in the environment. To recall the estimate, each centered endpoint density has Haar norm at most $e^{3\beta}$, and each of the other $k-2$ convolutions contracts centered functions by at most $e^{-1/(16n^2)}$. Fixed translations are isometries. The argument uses only the individual link laws and therefore also works for the staggered marked subsequences.

If $X,Y,Z$ are independent Haar rotations, any three of $X,Y,XZ,YHZ$ are independent Haar. When both $X,Y$ are shown the third uses a fresh $Z$. If $X$ is missing, $Y,YHZ$ recover $Z$ with $H$ fixed and $XZ$ uses a fresh $X$. The case of missing $Y$ works by interchanging the roles of the two top readings. The reference law is independent of $H$.

Take a fixed triple per height. Conditional on the environment, its entire stack has density relative to the reference product Haar law $\nu$ between $l=(1-\eta)^{3M}$ and $u=(1+\eta)^{3M}$ for $\eta<1$. This follows by multiplication before pushforward, then integration over preimages. The same bounds work for scalar images. Center a test $f$ in the actual marginal. Then

$$
\|Sf\|_{2}\le\|\mathbb E[f\mid\text{environment}]\|_2
\le\frac{u-1}{\sqrt l}\|f\|_{2}.
$$

Indeed, the environment includes the adjacent slice. The projection onto that slice is the stationary reversed transfer, equal to $S$ by reversibility. The conditional mean has actual mean zero, so its squared norm is no larger than its squared deviation from the constant $\nu f$. Cauchy–Schwarz with $|d\mu_{\rm cond}/d\nu-1|\le u-1$ and $\mu\ge l\nu$ gives the bound. For the three full matrices the bound holds on the full stationary slice before restricting to physical observables.

If $1\le\beta=O(\log L)$ and $M$ grows at most polynomially, $M\eta$ tends to zero faster than any inverse power of $L$. Thus the right side vanishes uniformly for unit tests. This does not include a fourth value, any rule that uses that missing value to choose the three, or arbitrary additional information from the unobserved links.

## The fourth reading

Let $W=\tau(X)\tau(Y)\tau(XZ)\tau(YHZ)$ and $s=r^k$. For uniform $Q$, the expectation of $\tau(Qa)\tau(Qb)$ is $a\cdot b/4$. For a fixed unit $Q$ the deviation from that value is at most $3/4$. The paired **quadratic**, **replacement** and **cubature** lemmas prove the coordinate arithmetic. The equal-weight four-basis rule integrates a homogeneous quadratic exactly because its second moment is $I/4$.

Replace the conditional laws by the uniform second moment, one at a time. Each remaining trace is bounded by one. Integrating out $X$ first gives $\tau(Z)/4$, with error at most $3s^2/4$ from the actual conditional value of that pair. Integrating $Y$ next gives $\tau(HZ)/4$ with the same bound before the earlier factor of four. Integrating $Z$ last gives $\tau(H)/4$ from $\tau(Z)\tau(HZ)$, using cyclicity. Therefore

$$
|64\,\mathbb E[W\mid\text{environment}]-P|
\le64(1+1/4+1/16)\,3s^2/4=63s^2.
$$

This gives an estimator in expectation. Individual readings can be ambiguous. For $X=Y=i$ and $Z=1$, both $H=1$ and $H=-1$ give four zero traces.

## Positive-time replacement

For any variable $f$ let $f^\circ=f-\mathbb E f$. The target $P$ is a function of the unmarked middle-slice links. Conditional expectation onto the adjacent slice and centering are contractions, so

$$
\|S(64W-P)^\circ\|_2\le63s^2.
$$

The same bound holds for later steps. It bounds error in a pairing with any unit test. For the projection to energies at most $E$ multiply by at most $e^{aE}$. For finite signed sums the errors add with absolute coefficient weights. If both endpoints are replaced, one may allocate at least one step to each and use the norm bounds of the original or recovered endpoints. For a one-step correlation use one replacement at a time by self-adjointness. The constants also control any polynomial number of such tests with polynomial total weight in the stated regime. This supplies no interchange at infinite physical time.

For a same-time reconstruction let $F=64\sum_{h}W_h/M$. Conditional independence, $|W_h|\le1$ and the bias estimate give

$$
\|F-P\|_2^2\le4096/M+3969s^4.
$$

The [return proof](RETURN.md) gives $\|P^\circ\|^2\ge1/(50\beta^2)$. Hence for $M=L$ and logarithmic or slower running the relative norm error tends to zero. Normalizing the two centered vectors changes their distance by at most twice the error divided by $\|P^\circ\|$. Their one-step normalized returns then differ by a quantity tending to zero. Any fine-lattice spectral projector preserves this norm comparison. All heights are in one slice, and all target edges are reused. No independent copies of the target are needed.
