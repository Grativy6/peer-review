# Einstein’s two flashes

**Can every observer in a plane miss a recoil?** Yes, even when each observer knows their own velocity and measures the energy of each flash separately. One more direction can settle the question.

[Open the experiment](https://grativy6.github.io/peer-review/two-flashes/explore.html) · [Mathematical checks](PROOFS.md) · [Sources and replay](VERIFY.md) · [Lean client](Check.lean)

This is a focused review of Albert Einstein’s [three-page paper of 1905](https://doi.org/10.1002/andp.19053231314), *Does the Inertia of a Body Depend upon Its Energy-Content?* We check what follows from the stated experiment and what can be inferred if a record keeps the energies but drops the directions.

## What Einstein assumed

On [page 640](https://upload.wikimedia.org/wikipedia/commons/thumb/d/da/Einstein-Energieinhalt.djvu/page2-960px-Einstein-Energieinhalt.djvu.jpg), Einstein sends equal amounts of light in opposite directions. He explicitly says the emitter stays at rest. He balances energy in two frames. On [page 641](https://upload.wikimedia.org/wikipedia/commons/thumb/d/da/Einstein-Energieinhalt.djvu/page3-960px-Einstein-Energieinhalt.djvu.jpg) he uses the same additive offset before and after emission and reads the inertial mass change from the low-speed kinetic-energy term.

**Verdict.** The change in mass follows under those conditions and the low-speed calibration explained below. The experiment fixes a difference. The broader step to arbitrary energy transfers needs further reasoning about the body and its motion. Earlier researchers already debated the breadth of the argument. [Historical context](VERIFY.md#historical-context)

## Flip just one arrow

Use units with $c=1$. Begin with a body at rest with energy 20. Two flashes each carry energy 5. Give the first momentum $(4,3,0)$ in both cases. Its length is 5 by the Pythagorean theorem.

| Quantity in the original frame | A · Opposite flashes | B · Sideways kick |
| --- | ---: | ---: |
| Second light momentum | $(-4,-3,0)$ | $(-4,3,0)$ |
| Final body momentum | $(0,0,0)$ | $(0,-6,0)$ |
| Energy left in the body | 10 | 10 |
| Final rest energy | 10 | 8 |
| Final kinetic energy | 0 | 2 |
| **Rest energy lost** | **10** | **12** |

Both bodies lose 10 units of **total energy in the original frame**. In B the body recoils. Its final rest energy is $\sqrt{10^2-6^2}=8$. The extra two units of rest energy lost show up as motion.

This modern comparison uses the relativistic energy–momentum relation as an input. It tests what can be inferred from the measurements. It cannot serve as an independent derivation of that relation. Einstein stipulated A. We introduced B.

## Give the reader only the energies

A moving observer sees energy $\gamma(E-\boldsymbol\beta\cdot\mathbf p)$, where $\boldsymbol\beta$ is velocity divided by $c$. For an observer moving anywhere in the $x$–$z$ plane, the vertical component of momentum makes no contribution. All these observers receive the same numbers in A and B, at every subluminal speed.

At speed $0.6c$ along $x$, both cases give

| Initial body | Flash 1 | Flash 2 | Final body |
| ---: | ---: | ---: | ---: |
| 25 | 3.25 | 9.25 | 12.5 |

Now turn toward $y$ at the same speed.

| Case | Initial body | Flash 1 | Flash 2 | Final body |
| ---| ---: | ---: | ---: | ---: |
| A | 25 | 4 | 8.5 | 12.5 |
| B | 25 | 4 | 4 | 17 |

Both accounts still balance. [Try the turn](https://grativy6.github.io/peer-review/two-flashes/explore.html). The pictures reveal the direction of each flash so you can check the reasoning. The mathematical reader has no such picture.

**The exact requirement.** For known initial rest energy and known equal flash energies in the initial frame, energy-only measurements determine the final invariant mass for every allowed event exactly when the observer velocities span space. Three linearly independent directions suffice in three dimensions, even using just the light totals. Two cannot give a universal guarantee, even with the flashes labeled. An alternative is to retain the opening angle between the rays in the initial frame. [Proof](PROOFS.md#which-observers-suffice)

## A sign check for readers of the German text

The [page 640 transcription at revision 5100247](https://de.wikisource.org/wiki/Spezial:Permanenter_Link/5100247) prints two internal plus signs in the equation immediately below *Durch Subtraktion*. The [printed page](https://upload.wikimedia.org/wikipedia/commons/thumb/d/da/Einstein-Energieinhalt.djvu/page2-960px-Einstein-Energieinhalt.djvu.jpg) and the [English translation](https://www.fourmilab.ch/etexts/einstein/E_mc2/www/index.html) both have minus signs.

Set the observer speed to zero. The right side vanishes. The plus version gives $2L$ on the left. The printed subtraction gives zero, as it should. The two readings differ by exactly $2L$ at every speed. [Calculation and source comparison](VERIFY.md#the-two-signs)

*Chris Pang with Hearthline (OpenAI Codex). AI-assisted source comparison, mathematics and formalization. This is an independent reading of a published paper, with no claim of priority.*
