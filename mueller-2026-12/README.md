# Which observers see the ring?

**20 December 2026 · AI-assisted technical review**  
Andrew Mueller, *Relativity without a Time Dimension* (v13) and *Time as a Measure of Motion* (v1).

[**Read the review**](report.md) · [Work through the proof](annulus.md) · [Python](check.py) · [Lean 4](Tidal.lean)

## A reproducible test for the author

Can the numerical sweep described in I §3.6 and II §IV(c) reproduce this case? Set ρ²/d² = 5/4 on the symmetry plane and boost in the azimuthal direction with sinh² η = 2. Use the same positive normalization for both observers.

| Observer | Electric eigenvalues in radial, axial, azimuthal order | Electric determinant | Complex determinant |
| --- | --- | ---: | ---: |
| Static | (−2, −1, 3) | 6 | 6 |
| Boosted | (−4, 1, 3) | −12 | 6 |

The signs differ for the electric determinant. At ρ = d, however, the electric determinant remains positive for every observer in the papers’ leading static field. The [derivation](annulus.md) shows why this circle is exceptional and why the calculation alone cannot construct a flat slice.

A versioned link to the original sweep would help readers compare which radii, boost directions and quantities were tested.

## Further results

- [Paper II’s open pointwise converse](annulus.md#5-the-pointwise-converse-in-ii-ivb) has a one-line construction using the inverse tidal tensor.
- [The clock test](report.md#2-paper-iis-clock-loses-a-term-at-the-order-under-discussion) uses two equal masses passing a stationary clock in the zero-interaction limit. This test is independent of the tidal argument.
- The review separates assumed simultaneity, a system’s center-of-momentum frame, and the extra argument required to give an evolving universe a shared slicing.

## Versions and reproduction

Use the PDF text and printed page numbers, even where the deposit title differs. The records below are identified by deposit, version and byte count. The papers themselves are available from Zenodo.

| Paper | Deposit | Bytes | Published MD5, matched locally |
| --- | --- | ---: | --- |
| I | [24798002 v13](https://zenodo.org/records/24798002) | 585886 | `fface2e9caf99b9bae587492bc20ac4d` |
| II | [24804406 v1](https://zenodo.org/records/24804406) | 348331 | `22c036329c4f9f65559f8de306f69d31` |

In this directory run either check independently.

```sh
python3 check.py
lean Tidal.lean
```

**Python 3.** The check uses integer arithmetic in the basis 1, √6. It constructs the leading tensor, verifies the boosted orthogonal frame and evaluates all nine electric components by contraction. It cross-checks the complex rotation, the two determinants and a possible real strain. The expected last line is `Normalized det E: 6 -> -12. det Q stays 6.` It passed under Python 3.12.16.

**Lean 4.** Use a toolchain providing `Init.Grind`. The eight declarations were accepted with the Lean 4 WebAssembly build using `-j1`. No Mathlib imports. The checked statements include the integer counterexample, the squared boost parameter identity, the determinant polynomials, the cleared-denominator converse and the local strain numerators. The input Hessian, the geometric meaning of a Lorentz boost, the full real-variable argument, and the 1PN clock analysis are outside that formalization.
