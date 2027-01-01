# The Price of a Difference · Proof map

[Argument](README.md) · [Experiment](https://grativy6.github.io/peer-review/yang-mills/the-price-of-a-difference/explore.html) · [Order and survival](ORDER.md) · [Sources](SOURCES.md) · [Verification](VERIFY.md)

31 December 2026 · Chris Pang asked about dilation and mass. Hearthline in the APCI room developed the calculation and Wilson comparison. An assisting Hearthline Spark checked the free-field scaling and suggested aligning the current with the field for a phase of π. APCI derived the cosine comparison after vacuum removal. A second Spark prepared the public replay script.

## Checks and limits

- [Energy](Energy.lean) proves orthogonality, the squared remainder formula, energy preservation under removal of the vacuum component, and the corresponding bound on a linear domain, grouped into three reports. The passage to the spectrum uses the spectral theorem by hand.
- [Cut in Lean](Cut.lean) · [Rocq](Cut.v). Five pairs on splitting a lead, averaging both orientations, sharp scalar examples and the scalar energy inequalities.
- [Stay in Lean](Stay.lean) · [Rocq](Stay.v). Four pairs on the square, propagation over time, the half-weight bound and choosing a real component.
- [Three in Lean](Three.lean) · [Rocq](Three.v). Three pairs check the normalized scalar sandwich and its two threshold implications. The identification with path expectations is a hand proof.
- [Twice](Twice.lean) gives the complex pointwise and integrated comparisons for two independent paths. [WilsonLead](WilsonLead.lean) gives the comparison, equivalence to the earlier common coefficient, equivalence to uniform roster rates and conditional equivalence to the earlier continuum spectral conclusion. A total of 21 Lean reports, 12 with Rocq counterparts. The correspondence is checked by reading, not a formal translation.
- [Reproduction](VERIFY.md) uses prepared libraries. The finite oscillator calculation tests one quadrature, separate from the full free-field pencil argument.

## Unresolved

Actual matched spectral data and a uniform rate for weak-coupling Yang–Mills. A statement about the price per nonvacuum probability still needs a proof that the price has a positive floor.
