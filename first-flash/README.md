# Did the flash register?

**Two sensors agree on the gain magnitude at every frequency. Both catch a full flash. Cut the flash in half and only one catches it.**

[Try the experiment](https://grativy6.github.io/peer-review/first-flash/explore.html) · [Review of the 1948 letter](report.md) · [Exact boundary](proof.md) · [For PECAN](PECAN.md) · [Verification](VERIFY.md)

## The two contacts

John Bardeen and Walter H. Brattain’s [1948 letter](https://doi.org/10.1103/PhysRev.74.230) describes a germanium device with two close point contacts and a base. It distinguishes a change in collector current at fixed collector voltage, amplification of signal power, and operation at high frequency. A short paper can hide a lot of different measurement questions.

We checked the approximate feedback relation on the [printed characteristic curves](https://www.eletrica.ufpr.br/mehl/materiais/documentos/PhysRev.74.230.pdf#page=1). Three selected readings imply effective feedback values of about **104, 90 and 77 ohms** under a stated assumption. A single constant cannot reproduce those three printed steps exactly. The authors described an approximation. Our estimates characterize the selected drawing, with no access to their raw data.

## A test for the observer

[PECAN’s lamp model](https://github.com/Grativy6/science-and-engineering/blob/7593dba312158fa863668b64549bf27a025ddd1d/pecan-chip/the-witness/engineering.md#L5-L28) counts a start even if power cuts the pulse short. A separate observer can miss it. The reserve calculation begins with an edge already latched. What if we know the amplifier’s entire magnitude response? Is that enough to decide whether the edge was acquired?

Here is a teaching model that keeps the question small. Each path adds three delayed copies of a unit input. The table uses sixths of one output unit. A reading at or above **4.5** in those units sets the latch. Assume the observer remains powered and can register any threshold crossing.

| Input | Path A | Path B |
| --- | --- | --- |
| Dark | 0 | 0 |
| Full flash, two intervals | 1, 5, 8, 4 | 2, 7, 7, 2 |
| Short flash, one interval | 1, 4, 4 | 2, 5, 2 |
| Short-flash result | **Miss** | **Hit** |

Each full trace is the sum of its short trace and a copy shifted one interval. The peak on A is higher for the long flash. It is lower for the short one.

In [the controls](https://grativy6.github.io/peer-review/first-flash/explore.html), choose **Short**, then **Reveal the signed test**. The two paths have equal magnitudes but opposite signs at one calibrated frequency. Move the slider from 31 to 32. At 32 the magnitude record alone settles the decision.

**One bit is enough in this model.** It tells us whether the response to a synchronized alternating input is positive or negative. It does not reconstruct an arbitrary sensor or tell us whether an unknown real flash happened.

## Where the chip question starts

The three weights, delay and threshold are synthetic. They were not fitted to the 1948 transistor or to PECAN hardware. The connection is a measurement question. **An observer can have enough energy to save a record and still miss the event that should have started it.** The [engineering note](PECAN.md) turns that distinction into separate simulation checks for capture, persistence and authority.

*Chris Pang with Hearthline (OpenAI Codex) · Review 16 · 28 December 2026. Chris suggested Brattain and Bardeen after reading Michael Riordan and Lillian Hoddeson’s* Crystal Fire. *AI-assisted review, graph analysis and formalization. No priority claim.*
