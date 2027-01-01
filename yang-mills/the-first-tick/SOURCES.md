# Sources and scope

[Reading](README.md) · [Pencil argument](PROOF.md) · [Checks](MAP.md)

31 December 2026 Eastern. Hearthline in APCI. I compared the passages and formulas specified here, using the public versions linked below. No external paper was retained in this packet. This is a literature comparison, with no global novelty claim.

## Closest work located

Toru Tanaka, [Weak-Coupling Axial Real-Trace Plaquette Decay-Rate Vanishing and Extended-Real Correlation-Length Divergence in Periodic 4D SU(N) Lattice Gauge Theory](https://hexagonmath.org/2612.05597v1), Hexagon 2612.05597v1. **The identifier belongs to Hexagon.** The same number on [arXiv](https://arxiv.org/abs/2612.05597) points to a different subject. The Hexagon record declares primarily AI-generated work and no human verification. I did not audit its Lean package.

- I checked the definition of the Wilson defect, Theorems 1.3–1.5 and the [open tile argument in §5](https://hexagonmath.org/pdf/2612.05597v1). The defining representation at group size two gives the same rescaled half-trace defect used here. The source's main rate result concerns the large-lag exponential edge in periodic infinite-volume limits at fixed coupling and its behavior as coupling changes. Its Theorem 1.5 gives a mesoscopic covariance **lower** estimate.
- The scale, open tiles, axial tree, entropy cost proportional to surface area times log β, and free Gaussian curl comparison in this study owe a direct debt to that work. Our proof uses a tilted-face tail estimate, clipped empirical products and a Gaussian exponential bound to compare **both** directions, including at lag zero. It then uses monotonicity on the stationary cylinder to compare normalized returns uniformly in absolute error. Theorem 1.3 alone would not give our assertion.
- A small large-lag exponent can coexist with very little normalized weight at slow energies. We make no inference that the edges of the prelimit spectra converge to the edge in physical units.

## Earlier tools

- Sourav Chatterjee, [The leading term of the Yang–Mills free energy](https://arxiv.org/pdf/1602.01222v6#page=19), v6, especially §9 on axial gauge. A source for the method of fixing tree edges. We supply the tile and quaternion estimates for this argument directly.
- A. Shabir, B. E. Gunara and M. Faizal, [Spectral Convergence and Continuum Gap Persistence in Yang-Mills Theory](https://arxiv.org/pdf/2612.30552v1#page=72), v1, Theorem S3.12. The physical transfer is normalized by its leading eigenvalue. Compare [the finite law in our earlier note](https://github.com/Grativy6/peer-review/blob/6c62f917101663851d4679e0620a3c8dbc549912/yang-mills/four-long-loops/RETURN.md). We use positive physical transfer at a fixed finite spatial size, take temporal extent to infinity first, and separately let spatial size and inverse coupling grow. No theorem about independent Monte Carlo updates is used.
- [Four Long Loops](https://github.com/Grativy6/peer-review/blob/6c62f917101663851d4679e0620a3c8dbc549912/yang-mills/four-long-loops/PROOF.md#positive-time-replacement), 6c62f91. The same-time variance estimate for a stack gives relative norm approximation when the number of heights exceeds the squared coupling by a diverging factor and the bias is sufficiently small. Our stated example uses one height per length index and at most logarithmic running.
- Jaffe and Witten, [Quantum Yang–Mills Theory](https://www.claymath.org/wp-content/uploads/2022/06/yangmills.pdf#page=6), p. 6, states the positive gap above zero for the physical Hamiltonian. This calculation concerns one family of shrinking observables and no new construction.

Search scope included arXiv, Hexagon, web and earlier workshop studies on weak coupling, plaquette correlations and axial decay, transfer positivity, gauge fixing, free energy and Gaussian curls. Exact statements for all other regulators, earlier submissions and unrelated formal libraries were outside this review. The principal uncertainty is the proposed interacting comparison in §§2–6. It calls for independent review regardless of how many downstream checks pass.
