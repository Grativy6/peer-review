# What the bound buys on a Wilson lattice

[Start here](README.md) · [Comparison proof](PROOF.md) · [Scope](SCOPE.md) · [Lean status](VERIFY.md)

## The actual pair

Use the time-open stationary Wilson slab of [Shabir, Gunara and Faizal, Appendix U, (U.245)](https://arxiv.org/pdf/2612.30552v1#page=525). For a faithful unitary representation of dimension $d_\pi$, embed a spatial link configuration by $\Phi(x)=(\pi(x_e)/\sqrt{d_\pi})_e$ with the real Hilbert–Schmidt inner product and induced product metric. Fix the temporal gauge. Up to an irrelevant constant the kernel is

$$
K(x,y)=e^{-\beta S(x)/2}\,
 \exp\!\left(-\frac{\beta}{2}\|\Phi x-\Phi y\|^2\right)
 e^{-\beta S(y)/2}.
$$

Here $S$ sums the spatial plaquette costs $1-\mathrm{ReTr}/d_\pi$ once per face with no $\beta$ in $S$. Let $\omega$ denote the positive unit vacuum, $\Lambda$ the top eigenvalue and $\nu$ product Haar. The stationary pair is $Q(dx,dy)=\omega(x)K(x,y)\omega(y)d\nu(x)d\nu(y)/\Lambda$. Thus the measure $\mu$ in [the comparison](PROOF.md) is $\omega e^{-\beta S/2}\nu$. Normalization absorbs the free Gaussian prefactor. For compact Lie groups the smoothness needed here follows at fixed cutoff from the smooth strictly positive kernel and its vacuum equation. Use the physical invariant subspace. The symmetry on the pair in temporal gauge is a **simultaneous** spatial change of frame.

For comparison with the square, if $A,B$ are the two ordered unitary routes around a plaquette, its cost is exactly $\|A-B\|_{\rm HS}^2/(2d_\pi)$. Traversing one route and returning by its own inverse always gives zero. That is the wrong return for detecting curvature. In the Gaussian interpolation the two orders refer to an exchange of endpoint arguments in a test function. They are not two substitute gauge paths.

## A volume-uniform bound we can actually prove

Take the fundamental representation of SU(2) in three spatial dimensions and one Euclidean time dimension. Let the spatial torus have side at least two. Use the pure plaquette action above. At every finite spatial volume and $0<\beta<1/10$ we obtain

$$
C_Q\le\frac{1}{2-20\beta},\qquad
\left\|T\big|_{\mathbf1^\perp}\right\|\le\frac{\beta}{2-19\beta}.
$$

Here $C_Q$ is the ordinary variance-over-gradient constant on the stationary pair, and $T$ is the normalized transfer acting on functions in ground-state coordinates. In particular for $0<\beta\le1/12$, its centered norm is at most $1/5$. For time spacing $0<a\le a_{\max}$ a common decay rate in physical time throughout that regime is $(\log 5)/a_{\max}$. This is a strong-coupling bound. The constants are conservative. Strong-coupling mass gaps are already known. See [prior work](SCOPE.md).

### Proof of the static estimate

1. Take a finite open chain of slices with density proportional to the product of successive $K$ factors, against product Haar. Each interior spatial action appears with full weight and the endpoint actions with half weight. The temporal terms use the two corresponding spatial links on adjacent slices. There is no time wrap.
2. Each SU(2) link is a unit quaternion on the unit three-sphere for our normalized metric. Its Ricci tensor is twice the metric. The same lower bound holds on the whole Riemannian product. Along product geodesics a factor of speed $v$ has derivative of norm $v$ and second derivative of norm $v^2$. Inversion leaves these bounds unchanged. Quaternion multiplication preserves the product of norms. A normalized trace is the real component. Its second derivative in absolute value is at most the square of the sum of the involved speeds.
3. Each spatial face therefore costs at most four times the sum of its four squared speeds. Each spatial link belongs to four such faces. Each temporal interaction costs at most twice the sum of its two squared speeds and each spatial link has at most two such neighbors. The lower Hessian bound for the negative log density is $-(16+4)\beta$ times the product metric. All counts include the orientations just specified. No factor for the volume or time length enters.
4. The weighted Bochner identity gives a Poincaré constant at most $(2-20\beta)^{-1}$ on the open chain. Explicitly, for the generator $\Delta-\nabla U\cdot\nabla$ of the density proportional to $e^{-U}$, integration of its squared action on a smooth test equals the integral of the squared Hessian plus $(\mathrm{Ric}+\nabla^2 U)(\nabla f,\nabla f)$. Apply this to the first nonconstant eigenfunction on the compact connected product. The positive curvature lower bound bounds its eigenvalue below. This is the standard curvature argument in the geometry and units above.
5. Pull a smooth test of the central adjacent pair back to the chain. Its gradient lives entirely in those two slots. Send both open ends to infinity at fixed spatial volume. Normalized powers of the compact strictly positive transfer applied to the constant endpoint vector converge to its nonzero projection on the unique positive vacuum. The central pair law therefore converges to $Q$. Bounded smooth tests, their squares and their gradient energies pass to the limit. Extend by Sobolev density. This step does not assume a gap uniform in the volume.
6. Apply the two-route comparison to every centered smooth scalar test. Density, self-adjointness and positive semidefiniteness give the centered norm bound. Positivity also follows from factoring the Gaussian kernel at time one half. The physical restriction inherits this full-space estimate. The scalar substitution in this argument is in [GaussianCheck.strong](GaussianCheck.lean).

The curvature estimate becomes uninformative at $\beta=1/10$. That number belongs to this proof. It is not a physical transition.

## The weak-coupling question, reduced to one shape per test

Work with a sequence $a_i\downarrow0$ and positive $\beta_i$, with the torus sizes allowed to vary. For a fixed word or linear combination $x$ in a form-dense family, let $z_i$ be the centered comparison state in stationary coordinates. Put

$$
c_i(j)=\mathrm{Re}\langle z_i,T_i^j z_i\rangle,\quad
k_i=\lceil1/a_i\rceil,\quad l_i=\lceil2/a_i\rceil,\quad
f_i=T_i^{k_i}z_i.
$$

Assume $c_i(k_i)\to F_x(1)$ and $c_i(l_i)\to F_x(2)$, the prescribed connected continuum returns, with genuine ordered continuum heat evolution and a nonzero centered state. These are positive-time inputs in the convention of [Appendix U, (L1)](https://arxiv.org/pdf/2612.30552v1#page=526). The normalization of $z_i$ at time zero may diverge. The Lean treatment uses sequences.

For $F_x(2)>0$ consider $H_{f_i}$ from the [two orders](PROOF.md). Choose $C_{i,x}$ bounding the variance divided by the gradient energy **for this function alone**. This is a static statistic of a specified function on two adjacent slices. Constructing the function still needs the physical law and the heated vector. The function depends on the cutoff. For nonzero invariant $f_i$, the ratio is well-defined on the compact connected model. Equation (3) of the proof excludes a constant when the mixed pairing is normalized. If $f_i=0$ the return is zero and the late inequality is automatic.

A sufficient test for a fixed $m>0$ is that every such $x$ has arbitrarily fine cutoffs at which

$$
\boxed{\qquad a_i(1+\beta_i C_{i,x})\le 1/m.\qquad} \tag{6}
$$

The same $m$ has to work on the dense family. Good cutoffs may differ between tests. One may also use a common static constant for the whole gauge-invariant symmetric pair sector. The numerical cost of that stronger requirement could be much larger.

### Why it suffices

At any successful cutoff, (1) bounds $c_i(2k_i+1)$ by $e^{-ma_i}c_i(2k_i)$. Indeed $B/(1+B)=1-1/(1+B)\le1-ma_i\le e^{-ma_i}$ for $B=\beta_i C_{i,x}$ under (6). The exact comparison before relaxation is $(e^{ma_i}-1)B\le1$.

The returns are nonnegative and log convex, $c(j+1)^2\le c(j)c(j+2)$, by taking the positive square root of the transfer and using Cauchy–Schwarz. The inequality at the last step propagates **backwards** through every earlier step. When an intermediate return vanishes use the undivided inequality. The ceiling bounds give $k_i\le l_i\le2k_i$ and $a_i(l_i-k_i)\ge1-a_i$. Thus

$$
c_i(l_i)\le e^{-m(1-a_i)}c_i(k_i).
$$

Convergence of the two sides passes the inequality from arbitrarily fine cutoffs to $F_x(2)\le e^{-m}F_x(1)$. A zero second return needs no estimate. [The positive-time argument](https://github.com/Grativy6/peer-review/blob/c1924c10012f05aa6b243e53c7c2eee13878357e/yang-mills/the-cost-of-a-whisper/PROOF.md) gives the continuum conclusion. [PairScale.torus](PairTorus.lean) constructs the finite transfers and continuum generator from the release and keeps the matching and bridge data as separate premises.

### What failure forces

If the proposed continuum rate fails, **one fixed test** has $F_x(2)>e^{-m}F_x(1)$. For every sufficiently fine cutoff and every valid cost for its indicated probe,

$$
a_i\beta_i C_{i,x}> 1/m-a_i.
$$

This follows by contradiction from the cofinal comparison and is checked in [Scale](Scale.lean). It requires the physical identification of the probe for a statement about the actual pair. Expensive probes by themselves do not refute the rate.

Even without guessing a common rate, a single matched word with $F_x(2)>0$ forces a lower bound. Put $\gamma_x=\log(F_x(1)/F_x(2))$. Take every $m>\gamma_x$ in the single-word obstruction and then let $m$ decrease. This gives

$$
\liminf_i a_i\beta_i C_{i,x}\ \ge\ 1/\gamma_x,
$$

with the infinite interpretation at zero. Hence when $a_i\beta_i\to0$ a bounded static Poincaré constant is incompatible with a surviving matched signal. A growing constant can be exactly right. The Gaussian example shows that the scale and coefficient can both be attained in the abstract class.

## Unresolved

The needed estimate is now an upper bound at the scale $1/(a_i\beta_i)$ on the actual weak-coupling family, at least along suitable cutoffs for every live test, with one common coefficient. The strong-coupling result cannot be used on that trajectory. Existence of the physical match and of the specified field theory remains a separate problem. No claim about indivisible physical length is used.
