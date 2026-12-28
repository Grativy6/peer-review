# Sources and replay

[Review](README.md) · [Proof details](PROOFS.md) · [Experiment](https://grativy6.github.io/peer-review/two-flashes/explore.html)

Checked 26 December 2026. This is a focused mathematical and textual review. No laboratory experiment, full historical survey or priority claim is intended.

## Source record

Albert Einstein, [*Ist die Trägheit eines Körpers von seinem Energieinhalt abhängig?*](https://doi.org/10.1002/andp.19053231314), *Annalen der Physik*, fourth series 18 (1905), 639–641. The publisher also numbers the volume 323. The paper records receipt on 27 September 1905.

| Printed page | Check |
| --- | --- |
| [639](https://upload.wikimedia.org/wikipedia/commons/thumb/d/da/Einstein-Energieinhalt.djvu/page1-960px-Einstein-Energieinhalt.djvu.jpg) | Transformation of light energy, referring back to [§8 of the earlier relativity paper](https://www.fourmilab.ch/etexts/einstein/specrel/www/). |
| [640](https://upload.wikimedia.org/wikipedia/commons/thumb/d/da/Einstein-Energieinhalt.djvu/page2-960px-Einstein-Energieinhalt.djvu.jpg) | Equal and opposite rays, body remaining at rest, two conservation equations, subtraction. |
| [641](https://upload.wikimedia.org/wikipedia/commons/thumb/d/da/Einstein-Energieinhalt.djvu/page3-960px-Einstein-Energieinhalt.djvu.jpg) | Same offset in both states, kinetic-energy comparison, low-speed reduction and general conclusion. |

We inspected the [three-page facsimile](https://commons.wikimedia.org/wiki/File:Einstein-Energieinhalt.djvu) visually, checked the [German transcription](https://de.wikisource.org/wiki/Ist_die_Tr%C3%A4gheit_eines_K%C3%B6rpers_von_seinem_Energieinhalt_abh%C3%A4ngig%3F) and compared [the 1923 English translation in John Walker’s 2001 electronic edition](https://www.fourmilab.ch/etexts/einstein/E_mc2/www/index.html). We use $c$ for Einstein’s $V$. The electronic editor’s comments are separate from Einstein’s text.

## The two signs

Compare the displayed equation after *Durch Subtraktion* on [printed page 640](https://upload.wikimedia.org/wikipedia/commons/thumb/d/da/Einstein-Energieinhalt.djvu/page2-960px-Einstein-Energieinhalt.djvu.jpg) with [German Wikisource, individual page revision 5100247](https://de.wikisource.org/wiki/Spezial:Permanenter_Link/5100247). We checked the typeset scan and the transcription’s rendered mathematical operators and TeX input. The article rendering under revision 5091507 also showed the discrepancy on the date checked. The link to the individual page pins the relevant transcluded text.

| Version | Left side |
| --- | --- |
| Print and English edition | $(H_0-E_0)-(H_1-E_1)$ |
| Transcription checked | $(H_0+E_0)-(H_1+E_1)$ |

Both versions have $L(\gamma-1)$ on the right. From $H_0-H_1=L\gamma$ and $E_0-E_1=L$, the second left side is $L(\gamma+1)$, an excess of $2L$. For $L>0$ this fails even at zero relative speed. Only the two signs immediately before $E_0$ and $E_1$ need changing. The subtraction between the parentheses stays in place. This finding applies to the cited digital revision.

## Historical context

The question about Einstein’s reasoning has a long history. [Stachel and Torretti (1982)](https://doi.org/10.1119/1.12764) analyzed the charge of circularity. We checked their bibliographic record and used [Francisco Fernflores’s survey, `2–3.1](https://plato.stanford.edu/entries/equivME/) for the account of their argument. [Hans Ohanian’s critical analysis, version 2](https://arxiv.org/abs/0805.1400v2) distinguishes the speed of the whole body from the internal motion of its parts and questions the sufficiency of the extended-body argument. For a teaching comparison, [Annus Mirabilis](https://annus-mirabilis.com/lab/me-01/) lets the reader vary the common-offset premise in the opposite-pulse case.

Our low-speed theorem isolates a conditional implication. It cannot decide whether a chosen extended system satisfies the input calibration. The observation that a law for changes leaves an additive reference free has prior discussion in the literature. The energy-only inverse problem here is a separate exercise. We do not attribute that question or access restriction to Einstein.

## Dependency check

| Step | Status |
| --- | --- |
| Transformation of one flash | Input from the 1905 paper. Maxwell’s equations are not derived in this project. |
| Sum of opposite flashes and subtraction | Passed algebraically, including separate before and after offsets. |
| Inferring a change in inertial mass | Conditional on the stated low-speed calibration and matching of reference terms. |
| Inferring an absolute mass–energy law from changes alone | Insufficient. The differences do not fix a common reference. |
| Kinematic test with recoil | Passed inside the modern model. Uses $c=1$, the positive mass shell, lightlike four-momenta, conservation and the energy transformation in [Particle Data Group, 2021 Kinematics, §49.1, Eq. 49.1](https://pdg.lbl.gov/2021/reviews/rpp2021-rev-kinematics.pdf#page=1). |
| Inferring final mass from energy readings | Exact criterion under the specified measurement model. A known opening angle or body velocity changes the information available. |
| Emission mechanism, dynamics of a particular body, detector error, gravity | Outside scope. |

## Lean replay

The first proof module and the modern modules are separate. [Ledger.lean](Ledger.lean) imports no kinematic model. [Motion.lean](Motion.lean) takes modern four-momentum as input. [Directions.lean](Directions.lean) and [Example.lean](Example.lean) use that second model. [Check.lean](Check.lean) imports both routes.

Use Python 3.10+ with a built Lean 4.33.1 and Mathlib [0df444a3](https://github.com/leanprover-community/mathlib4/tree/0df444a360eaa60ab8c11dca51a86af692955474) project. From that project root run

```sh
lake env python3 -B /absolute/path/to/two-flashes/replay.py
```

For an additional kernel implementation append `--second /absolute/path/to/lean4lean`. The [runner](replay.py) uses a fresh temporary directory, checks the compiler revision and compiles with warnings as errors. It checks named dependencies against `propext`, `Classical.choice` and `Quot.sound`, and runs the bundled `leanchecker` on the four proof modules.

The local run used the installed compiler and built libraries directly. All four proof modules, eight importing examples and 31 axiom reports passed. Lean4Lean at revision `67f63b0c818920dfaed2ad07ccff187a6a8fe1e3` checked 134 declarations from imports. These checks do not authenticate sources or discharge empirical assumptions.

## Try the display

Open [the experiment](https://grativy6.github.io/peer-review/two-flashes/explore.html) in your browser. There are no external dependencies. At 320, 390 and 960 pixels we checked all 361 integer headings in the plane, and 181 integer tilts for six headings. Counting positions on the controls once gives 1,441 settings at each width. A separate calculation used three-vector dot products and computed residual energy from invariant mass and momentum. These finite display tests supplement the general proof.
