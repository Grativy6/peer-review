# Sources and replay

[Review 08](README.md) · [RED-QUEEN-001](RED-QUEEN-001.md) · [Seeded transition](SEED.md)

**Checked 26 December 2026.** The checks concern selected mathematical statements and their implementations. No physical, commercial or whole-project certification is claimed.

## Source identities

| Source | Use |
| --- | --- |
| [Monolithic 102, 50e5119f](https://github.com/enuminous/Monolithic_102_EFMW/blob/50e5119fdf933ef3a8cbcf202ca34c503bc8c751/README.md) | Frozen formula labels. [ME-062](https://github.com/enuminous/Monolithic_102_EFMW/blob/50e5119fdf933ef3a8cbcf202ca34c503bc8c751/062.md) and [ME-063](https://github.com/enuminous/Monolithic_102_EFMW/blob/50e5119fdf933ef3a8cbcf202ca34c503bc8c751/063.md) describe the Red Queen rate and its zero condition. [ME-086](https://github.com/enuminous/Monolithic_102_EFMW/blob/50e5119fdf933ef3a8cbcf202ca34c503bc8c751/086.md) and [ME-088](https://github.com/enuminous/Monolithic_102_EFMW/blob/50e5119fdf933ef3a8cbcf202ca34c503bc8c751/088.md) are working constructs. |
| [Monolithic-102-Zoo-Lean4, 74bf4fb6](https://github.com/enuminous/Monolithic-102-Zoo-Lean4/blob/74bf4fb6455b582a1e6a3b10ef2f08a1c33b754e/Monolithic102/Formalized.lean) | Original, unchanged Lean 4.19.0 definitions. [Disposition register](https://github.com/enuminous/Monolithic-102-Zoo-Lean4/blob/74bf4fb6455b582a1e6a3b10ef2f08a1c33b754e/Monolithic102/ZooAudit.lean#L68-L94) leaves ME-062, ME-086 and ME-088 open. The file used also matches the [October freeze](https://github.com/enuminous/Monolithic-102-Zoo-Lean4/blob/01f51acb0b0e564105dcf7f14cc55998d41b91ce/Monolithic102/Formalized.lean). |
| [Aristotle-102, 7555c5bd](https://github.com/enuminous/Aristotle-102-Monolithic-Lean/blob/7555c5bdd133ac13c60fa06b17b6fa2e84feebca/RequestProject/Coherence.lean#L84-L119) | Credits the existing real equilibrium threshold. [Golden.lean](https://github.com/enuminous/Aristotle-102-Monolithic-Lean/blob/7555c5bdd133ac13c60fa06b17b6fa2e84feebca/RequestProject/Golden.lean#L80-L96) proves the inverse and null laws for linear scaling. These Lean 4.28 sources were read, without rebuilding their project. |
| [M. C. Wright, Consistency Revision 1](https://enuminous.substack.com/p/the-monolithic-equations-consistency) | Dated 11 August 2026. `41–43 and 85–88 supply the multiplier and an explicit external seed. The real rule in [Origin.lean](Origin.lean) is our transcription, composed by the actual upstream ME-088 operator. |

The analytic source and integer helper have different argument orders. Our real rate uses the integer helper’s order. We make no claim that a live application actually calls it with an unconverted gain. We do not identify the source’s abstract state space with our proposed real-line test in every application.

## Red Queen packet

[**Download the Red Queen verification packet (ZIP)**](https://github.com/Grativy6/peer-review/raw/refs/heads/main/two-zeros/RED-QUEEN-001.zip) for the Lean proofs, replay instructions and offline curve comparison. The original upstream Lean file is a separate input.

ZIP SHA-256  `21264e0dcdba3689c2392361d1ce9f3645719260a511146f2a73e9b9cb5c71c1`

## Main checks · Lean 4.19.0

Use Python 3.10+ and a Mathlib project pinned to [c44e0c8e](https://github.com/leanprover-community/mathlib4/tree/c44e0c8ee63ca166450922a373c7409c5d26b00b) with dependencies already built. Supply an LF checkout of [Monolithic-102-Zoo-Lean4](https://github.com/enuminous/Monolithic-102-Zoo-Lean4/tree/74bf4fb6455b582a1e6a3b10ef2f08a1c33b754e). Only its `Monolithic102/Formalized.lean` is read. Its expected SHA-256 is `4e20f77ecc70699c6cfa58fb5095d7fd045261cc0cd3a7141f377e723e6df38a`.

From the Mathlib project, choose the Red Queen checks alone or the full set.

```sh
lake env python3 -B /path/to/two-zeros/replay.py /path/to/Monolithic-102-Zoo-Lean4 --queen
lake env python3 -B /path/to/two-zeros/replay.py /path/to/Monolithic-102-Zoo-Lean4
```

The [runner](replay.py) verifies the file hash and compiler version, builds in a fresh temporary directory with warnings as errors and checks the names and axiom reports of the requested theorems. It installs nothing and performs no network operations. Only `propext`, `Classical.choice` and `Quot.sound` are permitted. Local runs used the installed compiler and dependency paths directly.

| Study | Results inspected | What is covered |
| --- | ---: | --- |
| [RedQueen](RedQueen.lean) | 10 | Original mismatch, coefficient and numerator interpretations, family of integer capacities, real interval bound and information loss |
| [Conversion](Conversion.lean) | 11 | Named gain conversion, endpoints, exact integer gain or fraction, rate and sign preservation, family and small controls |
| [Origin](Origin.lean) | 10 | Formula after any positive number of steps, exact ambiguity, recovery criterion, zero-seed control |
| [Reversible](Reversible.lean) | 8 | Reversible extension, minimal memory, involutive time reversal and projection from clear starts |
| [Limits](Limits.lean) | 7 | Finite-memory criterion, discontinuity and two noise models |
| [Experiment](Experiment.lean) | 7 | Seed intervention, timing control, unknown seed and source-label limits |
| [Check](Check.lean) | 10 | A separate client of the seed modules, including concrete numbers, the golden-ratio instance and negative controls |

Both runs passed. The 21 Red Queen reports are included in the full set of 63.

## Separate branch calculation · Lean 4.33.1

[After.lean](After.lean) was checked separately with Mathlib [0df444a3](https://github.com/leanprover-community/mathlib4/tree/0df444a360eaa60ab8c11dca51a86af692955474). It imports no modules from the 4.19 project. From the corresponding Mathlib project run

```sh
lake env lean -j2 -DwarningAsError=true /path/to/two-zeros/After.lean
```

The seven reports passed with the same axiom set. These are algebra and derivative checks on the two real polynomials and explicit trajectory. The integer implementation itself has no continuous-time evolution theorem here.

## Browser files

Open [the Red Queen](https://grativy6.github.io/peer-review/two-zeros/Queen.html) or [the two histories](https://grativy6.github.io/peer-review/two-zeros/TwoStarts.html) in your browser. Both work offline. Automated checks at 320, 390 and 960 pixels covered all 168 curve settings, nine handoff/replay combinations and 21 instrument thresholds. The visualizations illustrate the proofs. The displayed trajectories are exact for their small integer inputs.

## Provenance

Chris Pang and Hearthline (OpenAI Codex) examined the source-to-helper mapping. A parallel source-side discussion examined the real equilibrium branches and their stability with access to prior work. The explicit trajectory calculation followed that exchange. The named conversions and endpoint regression tests followed further discussion of how to check the parameter contract. The earlier real threshold theorem is credited above.

The seed study was prompted by a question about what a zero record retains. The first check used the frozen catalogue and its integer record. Locating Wright’s separate seeded convention changed the question to recovery of the incoming branch. The proposed reversible construction, intervention and noise tests are scoped to the explicit model in this note.

These were complementary analyses with shared source exposure. The chronology is reported by the participants. We have no independent record of all information access, no blinded replication and no source-author endorsement of this review.
