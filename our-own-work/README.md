# Review 18 · Our own work

**An author-side review of Primitive Axiom Layers and related papers**  
Christopher D. Pang · 28 December 2026 · Mathematical and software review with Hearthline, an AI assistant

[**Play GOLD**](https://grativy6.github.io/peer-review/our-own-work/gold.html) · [**Move the jump**](https://grativy6.github.io/peer-review/our-own-work/threshold.html) · [Replay the proofs](VERIFY.md) · [Download the complete review](https://github.com/Grativy6/peer-review/raw/refs/heads/main/our-own-work.zip)

We turned the review process on our own papers. We found one answer we had underestimated, two numerical choices that change conclusions, and a proof step that needs another hypothesis. This is a self-review. No external referee or journal decision is implied.

## Corrected editions

On 28 December 2026, Chris published three revisions on Zenodo. Choose the earlier paper to check the finding or the corrected one to see the change.

| Finding | Edition reviewed | Corrected paper | Where to look |
|---|---|---|---|
| [The residual remembers the index](gold.md) | [GOLD v0.1](https://doi.org/10.5281/zenodo.22236848) | [GOLD v0.1.1](https://doi.org/10.5281/zenodo.25728820) | §6.1, p. 15 and the table on p. 21. The new corollary uses an exact residual and a known rotation. |
| [Four readings change the winning lag](cadence.md) | [CLEF v1.0](https://doi.org/10.5281/zenodo.21193511) | [CLEF v1.0.1](https://doi.org/10.5281/zenodo.25728810) | §4.6, pp. 9–10. Equation (52) counts all the pairs, including the last one. |
| [How soon is half?](threshold.md) | [BRRRT v2.0](https://doi.org/10.5281/zenodo.22261831) | [BRRRT v2.0.1](https://doi.org/10.5281/zenodo.25728817) | §§5.1–5.3, pp. 8–9. The onset and the first qualifying sample are separate. See also the [generation check](interfaces.md#a-change-can-restore-the-old-content) in §13.5, p. 18. |

The [source register](sources.json) and the replay tests refer to the editions reviewed. The [original review packet](https://github.com/Grativy6/peer-review/raw/a8bc963f6cdd99b672b3c00b9e1db53e63c813e3/our-own-work.zip) remains available. Other findings below have their own status.

## The surprising one

Turn a pointer by the golden angle and record the closest of six spokes. With three decimal places on the signed gap, **step 3 and step 4,184 both read spoke 1, gap −0.125**. Reveal the exact values and the step numbers are right there in the coefficients.

| Step | Gap in units of 60° | Coefficient of $\sqrt5$ |
|---:|---:|---:|
| 3 | $20-9\sqrt5$ | $-9$ |
| 4,184 | $28067-12552\sqrt5$ | $-12552$ |

Divide the coefficient by $-3$. You have recovered the step without the spoke. [Here is why the inverse exists](gold.md), and why a fixed finite display cannot do that for every step.

## Corrections and counterexamples

| Where | What changes | What still holds |
|---|---|---|
| [GOLD, after Theorem 3](gold.md) | The exact residual identifies the index. | Phase reconstruction and the warning about quantization. |
| [CLEF, equation (52)](cadence.md) | Count both ends of the sum. Four readings reverse the winning lag. | The cadence method with corrected normalization. |
| [BRRRT, §§5.1–5.3](threshold.md) | The infimum can be the excluded endpoint. A first qualifying instant need not exist. | A sharp closed bracket and sufficient conditions for the stricter bracket. |
| [One Carrier, Many Blocks, Proposition 1](carrier.md) | Pulling a write back by itself requires additivity for a uniform law. | Whole-state transport, identity wiring and a general net-increment formula. |
| [P3LA, §§13–14](interfaces.md) | A test for total disappearance misses a partial deletion. | Item-by-item conservation with separately checked discharge evidence. |
| [PAL, SC-22](five.md) | All six splits of 5 pass the same 13 checks and give the same output. | The original arithmetic replay theorem. External event values answer a stronger question. |

Each mathematical example has a [Lean source file](proofs) and a short argument. The six clients print 56 theorem dependency reports. The published [PECAN 1.0.4 checksum sheet](pecan.md) also refers to a previous inspection edition. The proposed replacement covers the actual four payloads while keeping the earlier conformance results separate.

## What we checked

- [PAL across editions](editions.md) follows eleven public releases. The 69 machine-bound observations in the 2.3 package reproduced, including 158 positive and 557 negative cases.
- [Spine and Atlas](atlas.md) follows the assumptions behind the claims, including the three newest test purposes. [Other papers](branches.md) traces applications and mathematical dependencies.
- [Interfaces and transactions](interfaces.md) includes a small SQLite model with competing writers and interrupted commits. [Software findings](replay.md) preserve both negative and positive results.
- [Scope and limits](coverage.md) distinguishes what this packet reruns from checks on separate packages. [Source register](sources.json) identifies 43 directly checked public files by DOI, size and SHA-256.

## Still open

Nothing here awards PAL v2.4 a complete release verdict. O04 and O25 still address one first-occurrence obligation. O63–65 still require review and their own version-bound evidence. The findings concern the specified mathematics, software and illustrated examples. They do not validate physical mechanisms or issue permission to act.

[Back to the gallery](https://grativy6.github.io/peer-review/) · [Chris’s public research record](https://orcid.org/0009-0001-5549-6889)
