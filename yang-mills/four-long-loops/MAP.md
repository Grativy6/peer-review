# Four Long Loops · Proof map

[Overview](README.md) · [Play](https://grativy6.github.io/peer-review/yang-mills/four-long-loops/explore.html) · [Sources](SOURCES.md) · [Verification](VERIFY.md)

31 December 2026 · Chris Pang asked Hearthline in APCI to follow the mass question. APCI designed the overlapping tower, conditional reconstruction and kernel derivative comparison. A Hearthline Spark supplied the single-link moment idea and checked the tower, variance and derivative estimates. Another drafted the quaternion files. APCI inspected and replayed the contributions with a replay script adapted by a third Spark. The full argument awaits independent review.

## Two arguments

- [The order of the paths](PROOF.md). The conditional law, arbitrary triple estimate, finite moment replacement, averaging over heights and spectral interpretation are written arguments. The interactive example uses eight unit quaternions, with an exact enumeration for that group only.
- [The square’s return](RETURN.md). The hand proof uses an ambient extension of a polynomial and a positive kernel. The integrated comparison and derivative table need the supplied Wilson law. The coefficient arithmetic and abstract consequences have separate checks.

## Which parts ran in both provers?

| Modules | Matched statement names | Scope |
|---|---|---|
| [Corner.lean](Corner.lean) · [Corner.v](Corner.v) | quadratic, cubature, collision, replacement, one_leg | Four-point average, exact hidden-sign example and quadratic replacement bounds on real coordinate quaternions |
| [Warm.lean](Warm.lean) · [Warm.v](Warm.v) | axial, transverse, shrink, sixty_three, raw, tangent, transfer, warm_bound | Numerical inequalities from the spherical identities, three errors and two polynomial regimes through the return bound |
| [Bridge.lean](Bridge.lean) · [Bridge.v](Bridge.v) | first, second, alternate, error, window, routes | Taylor contractions from the supplied blocks, variance accounting, window arithmetic and group cancellation |

[Readout.lean](Readout.lean) adds gram, visible, transfer and strong. These real Hilbert-space implications require the displayed Gram identities, size hypotheses, and in the last result a norm contraction. Names were compared automatically and meanings by hand. The 19 paired reports and four extra Lean reports do not constitute a kernel proof of the Wilson analytic realization.

## Unresolved

No fixed physical energy window or common positive decay rate has been established. Does the recovered signal leave appreciable spectral weight below a cutoff fixed in physical units, with compatible renormalization and the correct order of limits?
