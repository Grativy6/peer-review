# Controls, sources and open boundary

[Overview](README.md) · [Proof](PROOF.md) · [Wilson](WILSON.md) · [Checks](VERIFY.md)

## A case in which the coefficient cannot improve

Let $X,Y$ be centered jointly normal real variables of variance $\sigma^2$ and correlation $0<r<1$. Their precision matrix has diagonal $\alpha=1/(\sigma^2(1-r^2))$ and off-diagonal $-\beta=-\alpha r$. In the pair formula take $\Phi x=x$ and the endpoint measure proportional to $\exp(-(\alpha-\beta)x^2/2)\,dx$. The static symmetric Poincaré constant is

$$
C=\sigma^2(1+r)=1/(\alpha-\beta).
$$

Rotate to the independent sum and difference coordinates and use the Gaussian Poincaré inequality. The sum direction attains the larger variance. For $f(x)=x/\sigma$ we have $Tf=rf$. Therefore $B=\beta C=r/(1-r)$, and the two-route cap $B/(1+B)$ is attained. This is a sharpness example in the Gaussian class. Its noncompact endpoints are handled by explicit Gaussian evaluation below. It makes no claim that the constant is optimal on compact Wilson groups.

Writing $\sigma=1$ for the following calculation, $\mathbb E[X\mid Z_t]=c_t Z_t$ with $c_t=B/(B+t)$. Thus

$$
A_t=\frac{B(1+r)}{B+t}-r,\qquad E_t=\frac{\beta B(1+r)}{(B+t)^2}.
$$

For either time orientation the squared gradient after factoring out $c_t^2$ is $(1-t)^2+t^2$. For their average it is $1/2$. At $t=1/10$ the two numbers are $0.82$ and $0.50$. Using the half-cost bound on the single order fails for every $t\ne1/2$. The normalization removes the remaining $t$ dependence,

$$
G_t/(A_t+r)=(X+Y)/(2(1+r)).
$$

This checks equality in Jensen, the gradient comparison and correlation Cauchy–Schwarz. [GaussianCheck.attained](GaussianCheck.lean) realizes the normalized scalar Hilbert data for arbitrary positive $\beta,C$. It does not construct a probability measure in Lean.

To see the scale of the remaining question, prescribe $r=e^{-ma}$ and any $\beta>0$. Taking $\sigma^2=r/[\beta(1-r^2)]$ gives $a\beta C=a/(e^{ma}-1)\to1/m$. A static constant diverging as $1/(a\beta)$ is compatible with a finite positive physical gap in this model.

## Nonlinear and failure controls

For the normalized degree-$d$ Hermite polynomial of a unit Gaussian, the pair correlation is $r^d$. A direct conditional computation gives $A_t=[c_t(1-t+rt)]^d$. The two-variable gradient check in [check.py](check.py) uses two calculations. One computes covariance between the two orderings by Gaussian moments. The other expands in the independent sum and difference coordinates. Averaging discards odd difference degrees while preserving the pairing used in the proof. All sampled values are rational. These checks concern chosen finite parameters and never supply the physical hypothesis.

A two-state support would invalidate the proposed use of an intrinsic gradient inequality with a finite constant. All tangential derivatives vanish there while nonconstant centered functions remain. Our lower curvature argument uses connected compact manifolds. Another failure is to check a basis without its combinations. See [the earlier two-dimensional counterexample](https://github.com/Grativy6/peer-review/blob/c1924c10012f05aa6b243e53c7c2eee13878357e/yang-mills/the-cost-of-a-whisper/PROOF.md#2-a-test-at-times-one-and-two).

## Source and overlap check

Checked 29 December 2026. This is a self-review. We read primary preprints, their version metadata and the local pinned Lean sources where applicable. Web PDFs were consulted in place. No retained local PDF hash is asserted for the external mathematics papers. The replay inventory records release source and client hashes. Searches concerned Gaussian conditional contraction, entropic interpolation, static Poincaré bounds, Wilson slabs, and the strong-coupling regime. They were not exhaustive and establish no novelty priority.

| Source and locator | What was checked | Application |
| --- | --- | --- |
| A. Shabir, B. E. Gunara and M. Faizal, [Spectral Convergence and Continuum Gap Persistence in Yang-Mills Theory, v1](https://arxiv.org/pdf/2612.30552v1#page=510), (U.194)–(U.201), [stationary setup and (L1)–(L2)](https://arxiv.org/pdf/2612.30552v1#page=525), [Lean release](https://github.com/aslone186/yang-mills-mass-gap-lean/releases/tag/v1.0.0) | The row Fisher argument uses the derivative of a conditional expectation. A crude estimate pays for the total link count. The weighted divergence route needs control of a field and its derivatives. The authors already use cutoffs depending on the test. Their stationary target has density proportional to the kernel times both vacuum factors. | Verified for the definitions. Our cost is a static variance bound for one symmetric pair probe. It may itself depend on the volume. No upper estimate on the physical trajectory was imported. |
| L. Ripani, [Convexity and regularity properties for entropic interpolations, v1](https://arxiv.org/pdf/1711.08230v1#page=7), Definition 3 | The intermediate density has two heat factors, one running from each end. | Known after translation of notation for regular Euclidean data. Compact embedded endpoint measures need a separate argument, supplied directly in §2 of our proof. |
| B. Klartag and O. Ordentlich, [The strong data processing inequality under the heat flow, v1](https://arxiv.org/pdf/2406.03427v1#page=5), Theorem 1.1 and (19), Gaussian normalization on p. 4 | The single Gaussian noise channel contracts squared maximal correlation in terms of the input Poincaré constant. | Partial or adjacent result only. The present channel is reweighted at **both** endpoints and uses the joint pair constant. Identifying it directly with the single-noise law would change the experiment. |
| H. Shen, R. Zhu and X. Zhu, [A stochastic analysis approach to lattice Yang–Mills at strong coupling, v1](https://arxiv.org/pdf/2204.12737v1#page=19), (4.7), Corollary 4.5 and Corollary 1.6 | Product curvature, local Hessians, variance and strong-coupling decay are established themes. | Partial or adjacent result only. We recalculate the curvature charge for an open temporal-gauge chain of unit quaternion links. The lattice diffusion generator and the physical transfer are different operators. The comparison proof is needed to pass between the static inequality and return bound. |

Chris's [DARK v1.0](https://doi.org/10.5281/zenodo.21766026), figure 1 and §9.4, distinguishes a forced closing vector from an observed second path. We consulted the local PDF and the original release image. This motivated the question about keeping both orders. The gauge estimate follows from its own hypotheses.

## Audit findings

**Primary verdict for the physical mass-gap implication — conditional on a matched continuum family and the scale bound (6).** The Gaussian completion, coefficient signs, endpoint normalizations and the strong-coupling hand argument pass this self-review. The formal implications are separately replayed. The actual instance of the interpolating densities and the pair-gradient comparison is a hand calculation. A free choice of abstract Lean data satisfying the final scalar inequalities would be circular evidence for a physical application. Use the specified functions of the pair law.

The first missing estimate is an upper bound on the normalized cost of those functions along weak coupling. The strong-coupling example proves neither that estimate nor a field match. The static bound is sufficient. Its failure alone does not imply failure of a physical gap.
