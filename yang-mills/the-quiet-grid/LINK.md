# From one warm link to every recorded cut

[Overview](README.md) · [Counterexamples](LIMITS.md) · [Checks and attribution](VERIFY.md)

## 1. What can be conditioned independently?

Use a finite open segment of the stationary ground-state Wilson process in temporal gauge, with time zero strictly inside. The ground-state boundary factors depend only on the two ends. In the interior there are four spatial plaquettes and two temporal interactions per positive spatial link. The temporal-gauge stationary model and its physical restriction are as in [Appendix C](https://arxiv.org/pdf/2612.30552v1#page=79).

Take the straight coarse edges of length $r$. On each path leave its first and last links in the environment and mark the other $r-2$. No elementary plaquette contains two marked links. Along one line, consecutive collinear edges never meet as two sides of a plaquette. Parallel coarse lines have transverse spacing at least $r$. Perpendicular coarse lines can meet only at coarse vertices, and the end links there were excluded. In temporal gauge only one of the two spatial links of a temporal interaction is at time zero.

Condition on the entire remaining configuration, including the neighboring slices. The density of the marked variables is now a product, since each interaction contains at most one of them and the reference measure is a product. They need not have identical laws. This argument is on the original fine lattice, before pushing the law forward to the coarse record. It is not an assumption about independence in a renormalized action.

## 2. An inverse temperature pays for a short rotation

Write $dg$ for normalized Haar measure. For a single marked SU(2) link, identify the group with unit quaternions. Its conditional density is
$p(x)=Z^{-1}\exp L(x)$, with $L$ real linear on the four real coordinates and $|L(x)|\le6\beta$ on the sphere. Left or right multiplication by a unit quaternion and quaternion conjugation are orthogonal. Thus each adjacent face contributes a linear functional of norm at most $\beta$. In particular $Z\ge1$ by symmetry and Jensen, and $\|p\|_\infty\le e^{6\beta}$.

Every $g$ can be written as $(h^2)^n$ for $h$ of angle $0\le\theta\le\pi/(2n)$ by dividing the quaternion angle, choosing any axis at $-1$. Since $h+h^{-1}=2\cos\theta$,

$$
2\log p(x)-\log p(xh)-\log p(xh^{-1})
=2(1-\cos\theta)L(x)\le \frac{3\beta\pi^2}{2n^2}\le1.
$$

In particular $p(x)\le2\sqrt{p(xh)p(xh^{-1})}$, since $e^{1/2}\le2$. This compares opposite small steps. It avoids paying for a transition directly across the entire group. [WilsonStep](WilsonStep.lean) and [HaarStep](HaarStep.lean) check this implication under the indicated inputs.

### More general root condition

The same argument is available for a fixed compact matrix group with a declared bound $D$ such that each $g$ has $(h^2)^n=g$ with $\|\rho(h)-I\|_{\rm HS}/\sqrt{d_\rho}\le D/(2n)$, for the chosen $n$. Replace $\pi$ by $D$ in the size condition. Indeed for a single normalized trace term use cyclicity to write its value as the normalized real trace of $U$ at $x$ and of $U\rho(h)^{\pm1}$ at the two shifts. For an inverted link reverse the full product inside the real trace first. The matrix $2I-\rho(h)-\rho(h)^*$ equals $(I-\rho(h))^*(I-\rho(h))$. Its trace bounds the absolute value of its trace pairing with a unitary. Summing six terms proves the same log inequality. The Haar average of each normalized character term is nonnegative, since the average representation is the projection onto invariant vectors. A fixed compact connected Lie group with a faithful unitary realization has a finite such bound from its bi-invariant metric and a shortest one-parameter path. The general-group extension is a hand argument. The explicit constants below use SU(2).

## 3. The averaging norm

Let $F(x)$ be an isometric left-translation orbit in a real Hilbert space. Assume its Haar mean is zero and $\|F(x)\|=s$ everywhere. These assumptions hold for $F(x)=R_x f$ with $R_x f(z)=f(zx)$ on mean-zero Haar $L^2$. Translations are strongly continuous by continuous approximation. Write $m_p=\int pF$ and
$V_p=\int p\|F-m_p\|^2=s^2-\|m_p\|^2$.

Fix the root $h$ above. The distance between $F(xh)$ and $F(xh^{-1})$ is the constant $b=\|F(h^2)-F(1)\|$. Write $p_\pm=p(xh^{\pm1})$ and $u_\pm=\|F(xh^{\pm1})-m_p\|$. The triangle inequality and two real squares give

$$
 b^2 p(x)\le4(p_+u_+^2+p_-u_-^2)+\tfrac14 b^2(p_++p_-).
$$

Integrating gives $b^2\le16V_p$. A chain of $n$ translates then gives $\|F(g)-F(1)\|^2\le16n^2V_p$ for every $g$. Haar averaging the left side gives $2s^2$. Rearrange and use $1-u\le e^{-u}$ to get

$$
\boxed{\ \big\|\textstyle\int p(x)R_x f\,dx\big\|_2
\le e^{-1/(16n^2)}\|f\|_2.\ }
$$

This is [OrbitMix.contract](OrbitMix.lean) after supplying the translation orbit, density and root witnesses. The probability used for centering the input is Haar. The probability used to mix is the tilted one.

## 4. A product density close to uniform

Fix the environment. Each reported path is a product of $k=r-2$ independent tilted links and two fixed endpoint factors. A centered one-link density $p-1$ has squared Haar norm $\int p^2-1\le e^{6\beta}$. Convolution by every middle factor contracts centered functions by $\rho=e^{-1/(16n^2)}$. The same bound holds for left convolution and adjoints by inversion and Haar invariance. Fixed endpoint multiplications are isometries.

For clarity write the product without its two fixed ends. Its density at $g$ is the integral of $p_k((x_1\cdots x_{k-1})^{-1}g)$ against the first $k-1$ factors. Subtract one, leaving a centered last density. After averaging over $x_2,\ldots,x_{k-1}$ the result is a centered function of $x_1$ with norm at most $\rho^{k-2}e^{3\beta}$. Indeed, each operation on the argument $z=x_1^{-1}g$ is averaging $z\mapsto x_j^{-1}z$. Pair with $p_1-1$ and use Cauchy–Schwarz. Uniformly in $g$ and in the environment,

$$
|p_{\rm path}(g)-1|\le e^{6\beta}\rho^{r-4}=\eta.
$$

The endpoint estimate and exponent bookkeeping are in [LongPaths](LongPaths.lean). The convolution and path-law realizations are on paper.

## 5. A cruder route with direct minorization

Given the environment $y$, the $J$ measured products have independent conditional densities, with joint density $p_y$ relative to product Haar $H$. Thus $(1-\eta)^J\le p_y\le(1+\eta)^J$. At any later slice the pair law $M$ of the two reported grids dominates $(1-\eta)^J H\otimes\mu$, by conditioning on the first grid's environment, which includes the other slice. The marginal is at most $(1+\eta)^J H$. Gauge quotients preserve these comparisons. Hence

$$
 M\ge c\,\mu\otimes\mu,\qquad c=\left(\frac{1-\eta}{1+\eta}\right)^J.
$$

The uniform jump-form quotient is at least $c$, and conductance at least $c/2$ when the respective test populations are nonempty. This follows directly by integrating the square of the increment, or testing a cut. [CoarseCuts](CoarseCuts.lean) and [Price](Price.lean) prove these implications with the release's actual definitions. This route loses at most $2J\eta$. The next argument improves that dependence.

## 6. Pay for fluctuations before combining the paths

Use $0\le\eta<1$. A single density $p_i$ satisfies $(1-\eta^2)/p_i\le 2-p_i$, so its mean reciprocal is at most $1/(1-\eta^2)$. Conditional independence gives $c_0\int p_y^{-1}\,dH\le1$, with $c_0=(1-\eta^2)^J$.

Let $f$ be a real unit signal on the grid in its actual marginal. Let $g$ be any centered square-integrable test of the environment, whose law is $Q$. Subtract the product term $c_0\int gf\,dQ\,dH=0$. Cauchy–Schwarz now gives

$$
\begin{aligned}
|\mathbb E[f g]|^2
&=\left|\int p_y f g (1-c_0/p_y)\,dH\,dQ\right|^2\\
&\le\int g(y)^2\left(\int p_y-2c_0+c_0^2/p_y\,dH\right)dQ\\
&\le (1-c_0)\mathbb E[g^2]\le J\eta^2\mathbb E[g^2].
\end{aligned}
$$

The inner integral in the second line integrates all three terms. This is the nonlinear estimate in [JointMix](JointMix.lean) and [SignalBounds](SignalBounds.lean) for continuous data. All needed variables may be taken on a *finite* slab containing a neighbor on either side and the comparison slice. The fixed conditional densities are continuous and strictly positive there. Continuous functions are dense under the finite Borel probability laws on these compact matrix spaces. Approximate, center and normalize the test functions and use Cauchy–Schwarz in the joint probability to pass to the limit. Apply to real and imaginary parts for the complex Hilbert space.

For centered $f$, take $g$ to be the conditional expectation of $f$ given the adjacent full slice. Reversibility identifies its norm with $\|Sf\|$. The estimate gives $\|Sf\|\le\sqrt J\eta\|f\|$. Here $S$ can equally be written in the stationary picture or its unitarily equivalent ground-state representation. The physical insertion is the coarse function multiplied by the fine vacuum in Haar coordinates. Independent per-link gauge changes at the endpoints of the comparison have not been imposed.

## 7. What follows at the matching step

For any integer $\ell\ge1$ the centered compression has norm at most $d$ by contraction. At $\ell\ge2$ put a factor of $S$ on both sides and get $d^2$. For a centered indicator, whose squared norm is $p(1-p)$, this gives
$M_\ell(B,B)\le p^2+d\,p(1-p)$. Subtract from $p$ to get the advertised bound on escape, with no subtraction of an absolute error independent of $p$. The same quadratic argument controls the jump form of every function. These are direct two-time estimates. No Markov property of the recorded process is required.

For the straight spatial products at a single time, repeated aligned blocking simply concatenates the paths. When the matching slice uses exactly this pushforward and its gauge quotient, the cut test has the form of the paper's (8.1). Neither a prescribed general effective boundary law nor arbitrary time-smeared states have been substituted into this derivation.

At low energies $\|P_E f\|\le e^{aE}\|Sf\|$. Consequently the measured subspace is fast in exactly the sense needed to project it out in the [residual test](ResidualRate.lean). An estimate inside a measured subspace alone would not have justified this step. We used the whole output of $S$ on that subspace, including what leaves it.

