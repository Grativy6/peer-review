# Source guide and credit

[Start](README.md) · [Replay](VERIFY.md)

## The development we used

Arshid Shabir, Bobby Eka Gunara and Mir Faizal, [*Spectral Convergence and Continuum Gap Persistence in Yang-Mills Theory*, v1](https://arxiv.org/abs/2612.30552v1), 18 December 2026. See the [finite transfer discussion](https://arxiv.org/pdf/2612.30552v1#page=7), [scope and reproducibility section](https://arxiv.org/pdf/2612.30552v1#page=41) and [Appendix C](https://arxiv.org/pdf/2612.30552v1#page=79). Our target implementation is [Yang-Mills Mass Gap Lean Code, release v1.0.0](https://github.com/aslone186/yang-mills-mass-gap-lean/releases/tag/v1.0.0). The release contains revision 146. It is a separate dependency. The authors' code, theorem names and hypotheses govern statements about their formalization.

The release's YM146_Report.md distinguishes indexed coverage from proof of complete correspondence to prose. Its main endpoint is conditional. The release reports checking inherited hashes and replaying 14 new modules. Here the upstream replay is a separate fresh build. The old object files were not imported. The [official problem description](https://www.claymath.org/wp-content/uploads/2022/06/yangmills.pdf#page=6) asks for a nontrivial quantum theory and a positive mass gap.

## Which code does which work?

| Release source | Existing result used | What this study changes |
|---|---|---|
| WilsonSectorKernel, WilsonSectorRank, WilsonSectorTaylor | Shifted character expansion, finite rank and pointwise-to-operator estimate | The scalar tilt is optimized and a converse price check added. The row formula for a given degree is unchanged. |
| WilsonSectorPhysical, WilsonSectorSpectral | Discarded-column bound and a retained test at twice the target | Positivity tested on a common vector gives a one-rate sufficient condition and a sharper general cap. |
| WilsonSectorTorus, WilsonHamiltonian, WilsonTransferMeasure | Compact-group Wilson transfer, gauge projection, physical and full generators, spectral measures | New client keeps the same construction and proves whole-band visibility and the new criterion. |
| RetainedTrial, RetainedWilson | Codimension-one trial test for raw matrix elements | Use the existing trial-to-center implication with the tighter one-rate hypothesis. |
| MatchedLowMass, FiniteEnergyMeasure, ResolutionLaws | Energy-window mass, Laplace representation, projection identities | Combine the discarded-column bound with a time-doubled mass estimate to bound projection loss. |
| TorusGridTest, PhysicalSamples, SampledThreshold, WilsonOrderedThreshold | Physical-time samples, ordered moment quotient, dense comparison and the continuum spectral endpoint | The new client uses powers of the finite retained matrix with a zero-time scalar, a larger set of permitted degrees and the one-rate test. |

The mathematical interface declarations in the torus, trial and continuum clients follow the release's types and quantifier order so that the new implications are comparable. In particular, their authors supply the Wilson and reconstruction theorems. We do not count those results as new proofs. The source inventory fixes the exact upstream files. The portable packet contains our clients and review materials only.

## Nearby methods

- [Liu, Wong and Kong on Gibbs sampling and augmentation](https://www2.stat.duke.edu/~scs/Courses/Stat376/Papers/ConvergeRates/GibbsSampling/LiuWongKongBiometrika1994.pdf) give context for conditional-expectation factorizations. [Vairinhos and de Forcrand](https://arxiv.org/abs/1409.8442) discuss auxiliary fields for gauge-theory representations. The specific labelled-count construction is derived directly in [COUNTS](COUNTS.md).
- The [Mathlib square-root monotonicity proof](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/SpecialFunctions/ContinuousFunctionalCalculus/Rpow/Order.lean) is used by the two-tick criterion. The remaining operations include classical compression, Rayleigh quotients, exponential tilting and completing the square. No general priority claim is made.
- For the earlier thin-loop investigation, compare [Chatterjee, Lemmas 12.2 and 12.3](https://arxiv.org/pdf/2006.16229#page=32). That earlier winding-loop calculation and the present projected-family proof are distinct. This work makes no claim that all Wilson loops become blind.

## Workshop lineage

Chris Pang chose the question, asked for replay and suggested looking back at PAL’s distinctions between admission, readout and persistence. Chat-Hearthline supplied the hallway constructions and two separately pinned Lean packages. [Review 21](https://github.com/Grativy6/peer-review/tree/main/yang-mills) established the earlier toy setting. The forward math room's Baker's Key emphasized keeping the same direction across measurements. The Kiln, developed by Chris and Room A, inspired preserving complete checked units across a stop. This replay used a separate per-module driver. Hearthline in the APCI room performed this extension, wrote the clients and prepared the checks.

## Unresolved

The count instrument needs a joint observation contract and suitably precise statistics. The finite row measurements require a basis, numerical certification and physical meaning. No reviewed proof of a uniform retained rate on the tuned family, or of the field identification needed to finish Yang–Mills, is supplied.

