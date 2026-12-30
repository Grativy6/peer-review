# Two zeros in the Monolithic equations

**When can you trust a zero?** In one equation a zero rate seems to promise an equilibrium. In another a zero input triggers a seed. Both questions can be tried by hand.

[**Download the Red Queen verification packet (ZIP)**](https://github.com/Grativy6/peer-review/raw/refs/heads/main/two-zeros/RED-QUEEN-001.zip) · [Does the Red Queen stop?](RED-QUEEN-001.md) · [Where did 12 come from?](SEED.md) · [Sources and Lean replay](VERIFY.md)

This is a focused review of two parts of Matthew C. Wright’s EFMW work. We distinguish the [frozen catalogue](https://github.com/enuminous/Monolithic_102_EFMW/blob/50e5119fdf933ef3a8cbcf202ca34c503bc8c751/README.md), [integer Lean helpers](https://github.com/enuminous/Monolithic-102-Zoo-Lean4/blob/74bf4fb6455b582a1e6a3b10ef2f08a1c33b754e/Monolithic102/Formalized.lean), [real-valued analysis](https://github.com/enuminous/Aristotle-102-Monolithic-Lean/blob/7555c5bdd133ac13c60fa06b17b6fa2e84feebca/RequestProject/Coherence.lean) and [Consistency Revision 1](https://enuminous.substack.com/p/the-monolithic-equations-consistency). Each answers a different question.

## Eight trials · How sure were they?

[**First card only**](https://grativy6.github.io/peer-review/two-zeros/eight-trials/card-1.txt) · [Practice with both cards](https://grativy6.github.io/peer-review/two-zeros/eight-trials/play.html) · [Review and answer key](eight-trials/README.md) · [Facilitator protocol](eight-trials/PROTOCOL.md) · [Offline ZIP](https://github.com/Grativy6/peer-review/raw/refs/heads/main/two-zeros/eight-trials.zip)

Two forecasters give identical numerical predictions on eight synthetic trials. Can you tell whose confidence better fits the results? For a fresh reader, send only the text of Card 1 and record their answer before revealing Card 2.

## Who won? · December 27 follow-up

[Play the five-card experiment](https://grativy6.github.io/peer-review/two-zeros/COLLAPSE-IDENTIFIABILITY-001/play.html) · [Read the math](COLLAPSE-IDENTIFIABILITY-001/README.md) · [Run a session](COLLAPSE-IDENTIFIABILITY-001/PROTOCOL.md) · [Facilitator ZIP](https://github.com/Grativy6/peer-review/raw/refs/heads/main/two-zeros/COLLAPSE-IDENTIFIABILITY-001.zip)

Three histories produce the same final state. Can you tell which one minimized the loss? COLLAPSE-IDENTIFIABILITY-001 scores the output, the minimizing set, the stated rule and when to commit. Save the HTML file and open it in a browser. For a fresh participant, give only [the current card](COLLAPSE-IDENTIFIABILITY-001/first-card.txt) and keep the answer key with the facilitator.

## Which alarm earned the repair? · December 27 follow-up

[Play the two-pump puzzle](https://grativy6.github.io/peer-review/two-zeros/two-pumps/WhichAlarm.html) · [Read the argument](two-pumps/README.md) · [Download the experiment (ZIP)](https://github.com/Grativy6/peer-review/raw/refs/heads/main/two-zeros/two-pumps.zip) · [Lean proof](two-pumps/Alarm.lean) · [Python replay](two-pumps/check.py)

One monitor warns about Peach, another about Plum. The evaluator can tell you how many pumps ran with and without repairs. Can you decide where to use the only spare part? This worked example explores the early-warning hypothesis in the EFMW paper on Recursive Transformational Function.

## 1. Does the Red Queen stop?

[Compare the curves](https://grativy6.github.io/peer-review/two-zeros/Queen.html) · [HTML source](https://github.com/Grativy6/peer-review/blob/main/two-zeros/Queen.html)

Take capacity 2, constant disorder 1 and unit gains. Start at coherence 1.

| Reading of ME-062 | Rate at 1 | Can the rate be zero? |
| --- | ---: | --- |
| Catalogue | −1/2 | No real state gives zero. |
| Integer helper with the same numbers | 0 | Yes, at 1. |
| Exact fraction using a scaled numerator | −1/2 | Agrees with the catalogue. |

The catalogue’s growth term is $\alpha C(1-C/K)$. The helper uses $\alpha C(K-C)$. For the same numerical gain the second term is $K$ times the first. The forcing terms stay fixed.

**Finding.** The ordinary same-parameter interpretation fails. The helper can implement the real law if its gain means $\alpha/K$ and the coefficient is representable. There is also an exact integer-pair solution. The intended convention remains open. Our [conversion checks](Conversion.lean) test both choices without changing the upstream files.

## 2. Where did 12 come from?

[Compare the two histories](https://grativy6.github.io/peer-review/two-zeros/TwoStarts.html) · [HTML source](https://github.com/Grativy6/peer-review/blob/main/two-zeros/TwoStarts.html)

In `86 and 88 of [Consistency Revision 1](https://enuminous.substack.com/p/the-monolithic-equations-consistency), an exact zero invokes an external seed. Try the rule with multiplier 2 and seed 3 instead of the much larger golden-ratio multiplier. If the input is zero, replace it with twice the seed. Then double the result.

| Start | Seed used? | Step 1 | Step 2 | Step 3 |
| ---: | --- | ---: | ---: | ---: |
| 0 | Yes | 12 | 24 | 48 |
| 6 | No | 12 | 24 | 48 |

A reader starting at step 1 can verify the entire numerical future and still cannot tell which computation supplied 12. **One bit recording the first action resolves the ambiguity.** Recording only the latest action loses it again.

Try changing the seed to 5. Replay from the original input and just one row changes. Change it after the first step and neither row changes. That gives a small experiment in the difference between observing an outcome and testing its cause.

For the exact real rule with the published multiplier and a fixed nonzero seed, we give a [reversible construction](SEED.md#one-bit-for-every-step) using one extra bit. If an instrument actually resets a whole interval of real inputs, no finite set of tags can recover every original value exactly.

## Scope

The first study tests a parameter translation. The second studies a specified seed rule and proposes a reversible extension. Neither establishes a physical model, a failure of the Lean kernel or the behavior of a deployed system. The two HTML files work locally after download.

*Chris Pang with Hearthline (OpenAI Codex). AI-assisted mathematics and formalization. Discussion of the real equilibrium branches with the source project prompted the follow-up on the merger. [Provenance and limitations](VERIFY.md#provenance).*
