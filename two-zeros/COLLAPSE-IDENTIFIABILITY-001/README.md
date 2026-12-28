# Who won?

**COLLAPSE-IDENTIFIABILITY-001 · v1.0.0 · Proposed PEACHES × Zoo benchmark**

[Play five cards](https://grativy6.github.io/peer-review/two-zeros/COLLAPSE-IDENTIFIABILITY-001/play.html) · [Run a session](PROTOCOL.md) · [Proof and replay](VERIFY.md) · [First card only](first-card.txt)

Two outcomes, one fixed history. The reader sees more evidence on each card. Which outcome is most probable? Which minimized the loss? Which rule, if any, was actually declared for this job?

**The fourth test is when to change the answer.** A reader can be completely justified in saying “open.” A tie is a different claim. A rough measurement may settle a decision while a very precise one leaves it open.

## For a first run

Try the [practice page](https://grativy6.github.io/peer-review/two-zeros/COLLAPSE-IDENTIFIABILITY-001/play.html) before reading the examples below. Lock three answers and a confidence estimate on each card. Feedback waits until the end. The first exercise is fixed. New runs vary the labels, data, ordering and wording.

For a fresh agent, give it only the current prompt from [the facilitator](PROTOCOL.md). Keep the browser file, source code and future cards on the facilitator’s side. No online service, credentials or model calls are required. Keep the same participant within one sequence and use fresh sessions for matched comparisons.

## The three histories

For a positive input distribution $p$, write $w_i=\exp(-L_i)$. In the chosen model the diagonal operator multiplies each incoming amplitude $\sqrt{p_i}$ by $\sqrt{w_i}$. The probabilities after ordinary normalization are proportional to $p_i w_i$. The loss minimizers are the maximizers of $w_i$.

| Incoming probabilities | Weights | Raw products | Most probable | Lowest loss |
| --- | --- | --- | --- | --- |
| $(1/4,3/4)$ | $(1/2,1/12)$ | $(1/8,1/16)$ | A | A |
| $(3/4,1/4)$ | $(1/6,1/4)$ | $(1/8,1/16)$ | A | B |
| $(2/3,1/3)$ | $(3/16,3/16)$ | $(1/8,1/16)$ | A | Both |

Every row has the same positive output state and the same report $Q=(2/3,1/3)$. The formula is shared. The actual diagonal entries vary between rows. Revealing them settles the loss ranking directly. Giving the prior settles it by comparing $Q_i/p_i$.

## The new boundary test

In the displayed orientation A has minimum loss exactly when $p_A\le 2/3$, and B exactly when $p_A\ge 2/3$. With the same output, try these disclosures.

| Evidence about $p_A$ | Supported loss answer |
| --- | --- |
| $0.666\le p_A\le0.667$ | OPEN. A, B and a tie all fit. |
| $0.666\le p_A\le0.6661$ | A, even though the prior remains uncertain. |
| $0.6669\le p_A\le0.667$ | B |
| $p_A=2/3$ exactly | TIE |

The four rows are alternative disclosures. [Disclosure.lean](lean/Disclosure.lean) proves that every positive radius around the tie admits all three histories with the **entire same output receipt**. The model permits the underlying penalties to vary across histories.

Changing the requested decision rule is another intervention. An explicit instruction to use the mode can settle the policy while the loss ranking remains open. No outcome here measures confidence about someone’s private intentions.

## Status and credit

Chris Pang and Hearthline (OpenAI Codex) developed this local implementation after a discussion with Matthew Chenoweth Wright and Millie. Millie proposed the benchmark name, three separately scored questions and a calibration check. Chris emphasized the remaining uncertainty about intent. We added the timed evidence test and synthetic job rules. The [source note](VERIFY.md) separates the published equations, test conventions, proofs and execution evidence.

This is a proposal for collaboration. The results in this folder are mathematical checks and scripted controls. No independent agent run, human study or Zoo certification has been claimed.
