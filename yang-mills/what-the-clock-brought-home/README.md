# What the Clock Brought Home

**Review 21 · [Chris Pang](https://orcid.org/0009-0001-5549-6889) with Hearthline · 31 December 2026 · AI-assisted research and formalization**

[**Read and play**](https://grativy6.github.io/peer-review/yang-mills/what-the-clock-brought-home/explore.html) · [Proof map](MAP.md) · [Sources](SOURCES.md) · [Lean](Steady.lean) · [Rocq](Steady.v) · [Replay](VERIFY.md) · [Download](https://github.com/Grativy6/peer-review/raw/refs/heads/main/yang-mills/what-the-clock-brought-home.zip) · [Gallery](https://grativy6.github.io/peer-review/#what-the-clock-brought-home)

Chris Pang asked for a historical and conceptual return to Yang–Mills. Hearthline in APCI prepared this reading and checked the comparison below. The clock, paths and classical fields already require a spacetime structure. This account explains where the time parameter enters the calculation. The origin of time itself is a different question.

An internal frame tells us how to name directions at a point. A connection tells us how to carry a direction along a path. A metric tells us how long the path is. A quantum Hamiltonian tells us how translations in time act on states. In the standard formulation these are different inputs. A loop can return a gauge-invariant number and still fail to tell us how long a trip took.

## The field and the measuring stick

Choose smooth classical SU(2) initial data on three-dimensional space. Take the electric field to be zero. In an anti-Hermitian convention, use a connection $A$ equal to $i(\pi/4)(\sigma_1\,dx+\sigma_3\,dy)$ on a neighborhood of the unit square, multiplied outside by a smooth compactly supported cutoff. The noncommuting constant matrices give nonzero curvature there. Gauss's constraint is satisfied. The half trace of the group commutator of the edge transports is $1/2$.

Scale the square by $R$ and the components of the potential by $A^{(R)}_j(x)=R^{-1} A_j(x/R)$. The parallel transport equation along the expanded path has the very same coefficient, since the path velocity supplies a compensating $R$. The entire transport matrix agrees under the given identification. Its trace is independent of the chosen base frame. Both derivative and commutator parts of curvature acquire $R^{-2}$ at corresponding points. The magnetic energy is therefore $R^3 R^{-4} E=E/R$. The argument scales the entire profile, including its transition region.

This freedom matters. Fixing a nonidentity holonomy while letting the loop grow does not bound classical energy from below. The example varies the loop as well as the field. It constructs no low-energy sequence of normalized quantum states orthogonal to the vacuum. Conversely, generating a quantum scale leaves the spectral question to be proved.

## Keep the limit order written down

[PublicWilson](https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/PublicWilson.lean#L83-L90) asks for mesh limits of suitable separated smeared tests at each fixed physical volume, followed by a volume limit along the supplied sequence. [JointExistence](https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/ChallengeSpec.lean#L177-L188) permits an extraction. [Our resolution filter](https://github.com/Grativy6/peer-review/blob/5d9460b10f67be3fe848e0f3b538a772537f622b/yang-mills/the-long-clock/WilsonRun.lean#L85-L96) uses large volumes at fixed depth inside the depth limit. [Our hypothesis](https://github.com/Grativy6/peer-review/blob/5d9460b10f67be3fe848e0f3b538a772537f622b/yang-mills/standing-room/AnyRound.lean#L25-L50) concerns particular diagonal transfer readings. Nothing in those definitions alone identifies the two routes. This is a check on a possible application. Neither statement asserts their automatic interchange.

In the page's separate example use units fixed once and put $b=(1+aL)^{-1}$ with dimensionless spacing $a$ and side $L$. Add a single zero-energy vacuum to multiplication by $x+b$ on $L^2([0,1])$. For any vector in this second space, Euclidean evolution tends to zero in norm by dominated convergence, including at $b=0$. Yet the spectral edge is exactly $b$. The constant unit function there has return $e^{-bt}(1-e^{-t})/t$. Hence

$$
\lim_{L\to\infty}\lim_{a\downarrow0} b=1,\qquad
\lim_{a\downarrow0}\lim_{L\to\infty} b=0.
$$

This example uses bounded operators and a simple vacuum throughout. It does not have a Wilson action. A way to avoid an interchange is to prove the needed estimate on the same extracted route that supplies the correlations. For the first $k$ tests choose a suitable volume far enough along that route to reach error $1/(2k)$ on all limiting row values. Then choose a fine enough mesh for the other $1/(2k)$ at that volume. A countable list follows by increasing $k$. This gives a diagonal for the stated readings only. Any estimate used must apply on the chosen sites, with the correct states, normalization, boundary conditions and physical times.

## What can we recover from a mixture of phases?

Here is a possible simplification once we have matched correlations. A long-lived constant in a mixed return may measure differences in the backgrounds. Subtracting a single global mean can leave this constant intact. Instead compare the same return at successive physical separations.

**Assumptions.** Let the space of phases $X$ be compact metric, with a Borel probability $\pi$ giving positive mass to every nonempty open set. Fix one test, a starting separation $t_0>0$ and a physical step $\tau>0$. Suppose every phase supplies a continuous-in-phase sequence of real autocorrelations with a finite positive spectral representation

$$
 C_\omega(n)=\int_{[0,\infty)} e^{-n\tau E}\,d\nu_\omega(E).
$$

The measure absorbs the factor at $t_0$. In particular a zero-energy atom is allowed. Use one common measure $\pi$ to average all times for this test. For a proposed floor $m>0$ let $q=e^{-m\tau}$. Write

$$
D_\omega(n)=C_\omega(n)-C_\omega(n+1),\qquad
A_n(\omega)=q^{-n}D_\omega(n),\qquad
\bar A_n=\int A_n\,d\pi .
$$

**Claim.** The following are equivalent for this test.

1. There is a finite ceiling for $\bar A_n$ along an unbounded subsequence.
2. In every phase, $D_\omega(n+1)\le qD_\omega(n)$ for every $n\ge0$.
3. Every $\nu_\omega$ assigns zero mass to $(0,m)$.

**Why.** Put $z=e^{-\tau E}$. Each contribution to $A_n$ is $(1-z)(z/q)^n$. It vanishes at zero energy and is nonnegative. Its second difference is the same expression multiplied by $(z/q-1)^2$. Integrating gives convexity at each phase.

If $A_{n+1}>A_n$ somewhere, set $g=(A_{n+1}-A_n)_+$. Then $g$ is continuous and has strictly positive average. Convexity and nonnegativity give

$$
 A_{n+k}(\omega)\ge k\,g(\omega) \quad(k\ge0).
$$

On the region where the rise was positive, every later increment is at least as large. Elsewhere the right side is zero. Thus the average exceeds every fixed ceiling eventually. This proves 1 implies 2. Nonincrease gives 1 with ceiling $\bar A_0$.

If there is positive measure inside $(0,m)$, some closed subinterval $[u,v]$ with $0<u\le v<m$ has positive measure. Its contribution is at least

$$
 (1-e^{-\tau u})\,e^{n\tau(m-v)}\,\nu_\omega([u,v]).
$$

That contradicts 2. Conversely, outside $(0,m)$ each term is zero or nonincreasing. This proves 3 implies 2.

**Scope.** For a physical spectral gap use the same $m$ across tests whose states span densely in the nonvacuum sector of the target phase. The ceiling and subsequence can depend on the test. The spectral projector onto $(0,m)$ kills each test vector, hence their span and closure. Coverage and the spectral representation must actually hold. One trace observable alone does not ensure them. A finite thermal trace with signals wrapping around the time period cannot simply be treated as an infinite-time vacuum return.

**Ways this can fail.** Give an exceptional slow phase zero weight and remove it from the support. The average misses it. Or retain uniform measure on $[0,1]$ and put the slow return at just one point, breaking continuity. Allow signed cross-correlations in place of positive autocorrelations and cancellation can occur. Finally, for a positive but very rare phase the first visible rise can be arbitrarily late. No finite run of decreases certifies 1.

## What the kernels checked

[Lean](Steady.lean) and [Rocq](Steady.v) check the polynomial square identity, propagation of a rise, the positive-part bound and the abstract equivalence of 1 and nonincrease for nonnegative convex sequences with an admissible strictly positive average. Lean also instantiates that average using integration of continuous functions against a finite full-support Borel measure on a compact space. The spectral representation, its use above, the limit example and classical scaling are pencil arguments. [Replay details](MAP.md).

## Unresolved

The public construction statement distinguishes the averaged hierarchy and a particular selected phase. The displayed definitions alone do not supply every positive spectral representation and continuity claim above for our entire proposed test family. Nor have we proved the common exponential estimate in 1 for physical Yang–Mills. The first task is to follow a single reflected, separated pair of insertions through the construction on its own chosen sites and check which correlations, phase laws and physical clock it actually supplies.
