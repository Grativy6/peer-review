# The Other Triangle · A Lean Proof of a Yang–Mills Mass-Gap Criterion

**[Chris Pang](https://orcid.org/0009-0001-5549-6889) with Hearthline · Review 21 · 29 December 2026 · AI-assisted mathematics and Lean formalization**

[**Lean theorem · PairScale.torus**](PairTorus.lean#L33) · [Sharp comparison](OneFunction.lean#L112) · [Equality case](GaussianCheck.lean#L48) · [Download the proof packet](https://github.com/Grativy6/peer-review/raw/refs/heads/main/yang-mills/the-other-triangle.zip)

A single symmetric function per test signal on two neighboring Wilson slices gives a sufficient condition for a common positive continuum decay rate. The Lean theorem uses the Wilson torus construction of [Shabir, Gunara and Faizal](https://arxiv.org/abs/2612.30552v1). It assumes positive-time matching, a nonzero signal and the indicated analytic bounds. The weak-coupling estimate remains open.

[Try both routes](https://grativy6.github.io/peer-review/yang-mills/the-other-triangle/explore.html) · [Proof](PROOF.md) · [Wilson application](WILSON.md) · [Sources and controls](SCOPE.md) · [Replay](VERIFY.md) · [Map](MAP.md)

[Early papers and the midpoint observation](EARLY.md) · [Review 21](https://github.com/Grativy6/peer-review/tree/main/yang-mills) · [Gallery](https://grativy6.github.io/peer-review/#the-other-triangle)

## What Lean checks

The [torus theorem](PairTorus.lean#L33) gives two implications. A common budget on a dense family of tests suffices for the continuum spectral conclusion. If the rate fails, [one fixed test](Scale.lean#L106) exceeds that budget on all sufficiently fine cutoffs for every valid certificate. [Inspect the analytic inputs](OneFunction.lean#L68) before applying either statement. Ten new modules passed kernel replay with 52 named theorem reports. The [Wilson argument](WILSON.md) includes additional hand proofs.

## Where the question came from

Chris asked us to pursue a common positive decay rate and remembered the discarded half of a square. It is in his [DARK v1.0](https://doi.org/10.5281/zenodo.21766026), Figure 1 on page 16 and §9.4, “Cost of becoming a triangle”, on page 17. The missing route carried no observed data. Here we have a joint law for two neighboring slices, so we can actually evaluate both orders. Chris proposed the research direction and its connection to DARK. Hearthline developed the argument, checks and formalization with him.

## Start at the square

Suppose a measurement responds with weights 0.9 and 0.1 on its two inputs. Reverse their order. The weights become 0.1 and 0.9. Both read a common signal with total weight one. The first measurement costs $0.9^2+0.1^2=0.82$ in squared sensitivity. Taking their average costs $0.5^2+0.5^2=0.50$.

In [the experiment](https://grativy6.github.io/peer-review/yang-mills/the-other-triangle/explore.html), click **Both routes**, then move the slider to the middle. At the midpoint the two orders already agree. This toy calculation is exact for a linear Gaussian signal. For the general proof we use the two orders of a conditional expectation and keep an inequality for its gradient.

## The bound

Take the actual stationary law of two neighboring Wilson slices $X,Y$ with coupling $\beta$. For a smooth centered signal $f$ write $N=\mathbb E|f(X)|^2$ and $r=\mathrm{Re}\,\mathbb E[\overline{f(X)}f(Y)]$. Construct one symmetric function of the pair by integrating normalized measurements of the two orders. Let $C$ bound its variance divided by its mean squared gradient. Then

$$
\boxed{\quad r\le \frac{\beta C}{1+\beta C}\,N.\quad}
$$

On the Gaussian equality family the coefficient cannot be improved under the abstract assumptions. For example, at $\beta C=1$ our earlier one-direction estimate allows a return of about $0.5488$. The two-direction estimate is exactly $0.5$, the actual return. The result has no explicit count of spatial links. The cost $C$ can carry volume dependence.

## How far this gets us

- **An actual regime.** For pure fundamental SU(2) with normalized trace and $0<\beta\le1/12$, the [open-chain argument](WILSON.md) gives a centered one-step norm at most $1/5$ across the finite spatial volumes considered. This is a strong-coupling example. The uniform rate there is at least $\log(5)/a_{\max}$ for spacings up to $a_{\max}$.
- **A sufficient test in the difficult regime.** Let each comparison signal evolve for one physical time unit, rounded up. For this heated vector, measure the static cost of the indicated symmetric function of two adjacent slices. Under the stated continuum matching, a common bound $a(1+\beta C)\le M$ at arbitrarily fine cutoffs for each live test would give a mass-gap lower bound $1/M$. The test set must be dense, including combinations. Good cutoffs may vary with the test.
- **A warning for anyone trying to bound the wrong quantity.** When $a\beta\to0$, an actual positive-time signal surviving the limit forces its static cost to grow. A constant independent of every scale would be too strong. The quantity to control is $a\beta C$.

[Lean checks](VERIFY.md) cover the algebra, Hilbert-space bounds, time integration under stated hypotheses and conditional spectral passage. The Gaussian bridge on a physical group manifold, the curvature estimate and passage from the finite open chain to the stationary pair are hand arguments.

## Unresolved

We do not have the required weak-coupling upper bound or the continuum field identification. A next test is to evaluate the normalized variance and gradient separately for a family of smeared insertions, comparing several volumes at fixed physical support. One small ratio on one observable would leave the dense-family question open.
