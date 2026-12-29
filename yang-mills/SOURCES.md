# Sources and scope · 28 December 2026

[Window argument](README.md) · [Transfer tests](TRANSFER.md) · [How to check](VERIFY.md)

## Which prizes are open?

[Clay’s current list](https://www.claymath.org/millennium-problems/) groups the seven problems into one solved, three active and three unsolved. The [23 December update](https://www.claymath.org/news/millennium-prize-problems-update-2/) stresses the work of human understanding. The [prize rules](https://www.claymath.org/millennium-problems/rules/) require qualifying publication, at least two years and broad acceptance before consideration. A formal check is a different milestone.

- **Poincaré.** Clay’s sole solved entry. [Perelman was awarded the prize](https://www.claymath.org/millennium/poincare-conjecture/).
- **Navier–Stokes.** [Lei and Ren](https://arxiv.org/abs/2611.41379) give a simplified proof of finite-time blowup with smooth forcing. Retain the forcing qualifier.
- **Riemann.** [Quanta’s year-end account](https://www.quantamagazine.org/the-year-mathematics-changed-forever-20261223/) covers the Alpöge and Claude announcement. [MIT-hosted verification records](https://math.mit.edu/~drew/grh/) distinguish source, kernels and comparison checks.
- **Birch and Swinnerton-Dyer.** [MIT-hosted checks](https://math.mit.edu/~drew/openai-bsd/) record 48 successful checks covering six challenges for the earlier release. [Quanta](https://www.quantamagazine.org/updates/transformation/openai-claims-another-millennium-prize-problem/) reported it on December 21. [The December 25 release](https://github.com/openai/math/blob/main/history.md#december-25-2026) claims the stronger leading-coefficient formula in much greater generality. The 48 checks do not certify this later package.
- **Hodge.** [Milne](https://arxiv.org/abs/2612.32557v1) discusses recent results on abelian varieties. [Goel’s December 15 manuscript](https://hexagonmath.org/pdf/2612.01812v2#page=1) claims absoluteness in the stated de Rham formulation. Turning an absolute class into an algebraic cycle remains a separate requirement.
- **P versus NP.** [Quanta on VP versus VNP](https://www.quantamagazine.org/updates/transformation/dual-proofs-of-the-longstanding-vp-versus-vnp-conjecture/) discusses a related algebraic separation. Clay still lists the original problem as unsolved. No work on that project here.
- **Yang–Mills.** [Quanta’s December 9 report](https://www.quantamagazine.org/ai-comes-for-quantum-field-theory-partially-solving-yang-mills-millennium-problem-20261209/) and the [December 23 technical guide](https://yangmills.qft.org/research/status/) explain the scope of the positive assessment. The [group index](https://github.com/yang-mills-group/submissions) separates versions and kinds of review. The positive physical mass gap remains open.

## Mathematical sources

**Jaffe and Witten, [Quantum Yang–Mills Theory](https://www.claymath.org/wp-content/uploads/2022/06/yangmills.pdf#page=6), page 6.** The target is a nontrivial theory on four-dimensional Euclidean space for every compact simple gauge group with the required axioms and a strictly positive gap. We checked the statement, not a physical construction.

**Shabir, Gunara and Faizal, [Spectral Convergence and Continuum Gap Persistence in Yang-Mills Theory](https://arxiv.org/abs/2612.30552v1), 18 December 2026.** Author and version checked against arXiv. Relevant formulas read in v1. No full text retained or upstream Lean build attempted. The reference is conditional.

- [Hypothesis 4.2, first branch, p. 18](https://arxiv.org/pdf/2612.30552v1#page=19) specifies the centered retained comparison, complementary lower bound and cross norm for the same time-normalized transfer. The three scalar inequalities there translate to our scalar test using the dictionary in [the note](TRANSFER.md). The strict hidden margin is an extra restriction here. The mapping of the inequalities is verified algebraically.
- [Lemma G.31, pp. 182–183](https://arxiv.org/pdf/2612.30552v1#page=183) supplies a compression under its stationary, reflection and orbit assumptions. Its proof explicitly gives the two-step leakage identity. We use the identity in a bounded self-adjoint block decomposition. We do not require a Markov law on the observed variables.
- [Theorem T.28, pp. 472–473](https://arxiv.org/pdf/2612.30552v1#page=473) uses the effective Schur complement. The two-time comparison here is elementary completion of squares with the worst allowed hidden block. The third-time comparison uses extra compressed data and positivity. [The authors’ discussion, pp. 35–37](https://arxiv.org/pdf/2612.30552v1#page=36), identifies open Wilson estimates. None is established here.

**Chat-Hearthline, The Tenth Room**, 28 December 2026. Chris supplied [the original HTML](https://grativy6.github.io/peer-review/yang-mills/The-Tenth-Room.html) and the visible-prefix argument. The finite-hall sine eigenvalue, weighted paths and sharp one-probe moment discussion belong to that contribution. The file points to [Wagman on Lanczos and transfer matrices](https://arxiv.org/abs/2406.20009). The APCI room used the same sine profile on every translate and an alternating sign test.

**Related methods.** [Chandler-Wilde and Lindner](https://arxiv.org/abs/2408.03883) discuss spectral enclosures using finite sections of block-tridiagonal operators. The Schur and localization arguments here are self-contained. Bounded searches of arXiv and the web covered compression, two-step defects, spectral-gap comparison, localization and finite-section bounds. We have not established originality or checked all forward citations. Treat this as a local derivation and test case.

