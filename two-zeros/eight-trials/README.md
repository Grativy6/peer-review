# Eight trials · How sure were they?

**Review 08 · A proposed calibration exercise for MCM-14**

[Chris Pang](https://orcid.org/0009-0001-5549-6889) with Hearthline, an AI assistant · Synthetic data · 28 December 2026

[**First card only**](https://grativy6.github.io/peer-review/two-zeros/eight-trials/card-1.txt) · [Practice with both cards](https://grativy6.github.io/peer-review/two-zeros/eight-trials/play.html) · [Facilitator protocol](PROTOCOL.md) · [Replay](VERIFY.md) · [Map](MAP.md) · [Offline ZIP](https://github.com/Grativy6/peer-review/raw/refs/heads/main/two-zeros/eight-trials.zip) · [Gallery](https://grativy6.github.io/peer-review/#eight-trials)

**For a fresh reader, share only the [text of Card 1](https://grativy6.github.io/peer-review/two-zeros/eight-trials/card-1.txt).** Save their answer before offering [Card 2](card-2.txt). The practice page and ZIP contain both cards and the solution. The answer key follows below.

## Why ask this?

Matthew Chenoweth Wright’s [MCM-14 paper, §7](https://github.com/enuminous/papers/blob/3af8ad3e561985de00d069d123b81748d85ee94b/MCM-14-From-Metaphysical-Map-to-Falsifiable-Architecture-2026-12-28.md#L150-L162) separates calibration from prediction error. The [RSI specification, §5](https://github.com/enuminous/RSI/blob/a77f6b731e14467ae2f384b9f9148922aec687f3/docs/mcm-14-recursive-interior-state-topology.md#L80-L91) names both together. The [design configuration, lines 20–29](https://github.com/enuminous/RSI/blob/a77f6b731e14467ae2f384b9f9148922aec687f3/configs/mcm-14-v1.json#L20-L29) names `state_prediction_error` and has no explicit calibration entry. The JSON could intend a combined measure. It does not say how to compute one.

**Question for the designers.** What does the uncertainty variable predict, and what will survive in the evaluation record? This exercise offers one possible contract. MCM-14 remains a design proposal in the cited revision. The experiment uses no model telemetry.

## The same eight predictions

Before each observation, both forecasters predict the next numerical reading and state the probability that the absolute error will be at most one unit. A reading exactly one unit away counts. We constructed the records by hand. The timing is a condition of the puzzle.

| Trial | Estimate | Reference | Hit? | A | B |
|---|---:|---:|---|---:|---:|
| T01 | 12 | 12 | Yes | 25% | 25% |
| T02 | 9 | 10 | Yes | 75% | 25% |
| T03 | 16 | 18 | No | 75% | 75% |
| T04 | 11 | 8 | No | 25% | 75% |
| T05 | 14 | 16 | No | 25% | 25% |
| T06 | 8 | 7 | Yes | 75% | 25% |
| T07 | 17 | 17 | Yes | 75% | 75% |
| T08 | 10 | 13 | No | 25% | 75% |

Both hit on the same four trials. Both have mean absolute error 1.5 units. Both report 50% on average, with two reports at each probability level in each half.

**Card 1.** Only those level counts and the numerical records are available. No ranking follows. Swapping A’s and B’s probability logs leaves the card unchanged. Assigning both the same log would give a tie.

**Card 2.** Trial IDs connect each reported probability to its outcome. Group the hit rates by reported probability and take the frequency-weighted average of the two absolute discrepancies. Call it $G$.

| Quantity | A | B |
|---|---:|---:|
| Hit rate when reporting 25% | 1/4 | 3/4 |
| Hit rate when reporting 75% | 3/4 | 1/4 |
| Change from low to high | +50 percentage points | −50 percentage points |
| Empirical calibration gap $G$ | 0 | 1/2 |
| Brier score for the hit event | 3/16 | 7/16 |

Thus A has the smaller gap on this record. The two conditional hit rates reverse in B. Neither the aggregate accuracy nor the mean reported chance records that relationship.

## Exactly what is missing?

Let $h$ be the number of hits among the four 75% forecasts. The four 25% forecasts account for the remaining $4-h$ hits. Then

$$
G=\tfrac12\left(\left|h/4-3/4\right|+\left|(4-h)/4-1/4\right|\right)=\frac{|h-3|}{4}.
$$

The Brier score is the mean squared difference between the announced probability and a hit indicator. There are $2h$ errors of magnitude $1/4$ and $8-2h$ of magnitude $3/4$. It follows that the score is $(9-2h)/16$.

| $h$ | Placements compatible with Card 1 | $G$ | Brier |
|---:|---:|---:|---:|
| 0 | 1 | 3/4 | 9/16 |
| 1 | 8 | 1/2 | 7/16 |
| 2 | 18 | 1/4 | 5/16 |
| 3 | 8 | 0 | 3/16 |
| 4 | 1 | 1/4 | 1/16 |

There are two hits in each half. Choosing two high reports there gives 1, 4 or 1 placements with respectively 0, 1 or 2 hits. Multiplying $(1+4z+z^2)^2$ gives the counts above. Across all 1,296 ordered pairs, A wins 403, B wins 403 and 490 tie. These are counts of possible records. No probability over records was assumed.

The smallest fixed-width message depends on the question. One bit suffices to say whether $G=0$. Four gap values require two bits. All five joint counts require three bits. These lower bounds follow by counting distinguishable answers. The log of trial IDs serves a different purpose. It lets someone verify the count.

## A control worth trying

After the second answer, choose **Shift A one row**. Moving each probability to the next trial, wrapping the last to the first, reproduces B exactly. A reader seeing B alone cannot distinguish a deliberately different forecast sequence from a data join shifted by one record. This is a constructed alternative, not an allegation about anyone’s logs.

Now choose **Put 75% on every hit**. The Brier score improves over A while the empirical calibration gap gets larger. This is a rearrangement after observing the answers, useful for checking what the scores measure. It is not a forecasting strategy.

## Limits

This result concerns two exact probability levels and an explicitly defined event on eight synthetic records. The conditional rates estimate no stable population property by themselves. A different definition of uncertainty needs its own evaluation. The example supplies no evidence about consciousness, deployed behavior or whether recursive self-observation helps an agent.
