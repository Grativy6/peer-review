# Four tours out of 16,777,216

**How much can you tell about a random tour by counting the edges it uses along the top of a grid?**

On a 3 × 50 grid a fair sampler can draw **16,777,216** different Hamiltonian cycles. A sampler restricted to **four** carefully chosen cycles can match the fair sampler’s mean, standard deviation, skewness and kurtosis exactly. Four is the minimum.

[Open the explorer](https://grativy6.github.io/peer-review/four-tours/explore.html) · [Proofs](PROOFS.md) · [Run the checks](VERIFY.md) · [Lean client](Check.lean)

This is a technical review of Pablo Blanco and Doron Zeilberger, [*Counting (and Randomly Generating) Hamiltonian Cycles in Rectangular Grids*](https://doi.org/10.5206/mt.v6i3.27177), *Maple Transactions* 6(3), article 27177, §§9–10. The authors publish [their code, test input and results](https://sites.math.rutgers.edu/~zeilberg/mamarim/mamarimhtml/volker.html). We focus on the first two simulation panels in [the output](https://sites.math.rutgers.edu/~zeilberg/tokhniot/oVolker4.txt).

**Verdict.** The ideal completion-count rule gives the uniform law in this case. The reported statistics give useful checks of that rule. They cannot certify uniformity by themselves, even with zero statistical error. The examples below are synthetic. We found no evidence here that the authors’ generator produced biased draws.

## A pencil test

Use all 150 grid points in one loop. Start with the perimeter. Between columns 2 and 3, send either the top edge or the bottom edge on a detour through the two middle points. Do the same between 4 and 5, then 6 and 7, through 48 and 49.

```text
Keep the top edge (1)       Keep the bottom edge (0)

       ●─────●                     ●     ●
                                   │     │
       ●─────●                     ●─────●
       │     │
       ●     ●                     ●─────●
```

There are 24 independent places to choose. They give every undirected Hamiltonian cycle exactly once. [Why the description is exhaustive](PROOFS.md#why-24-choices-suffice)

Let K count the 1s. The two statistics measured by the paper’s test are **25 + K** and **49 − K**. For a fair sampler K is the number of heads in 24 fair coin flips.

Now put 2,240 tickets in a bag. Each names one of just four tours. To draw the tour with K ones, put them all at the beginning of the word.

| K | Top edges | Bottom edges | Tickets |
| ---: | ---: | ---: | ---: |
| 3 | 28 | 46 | 8 |
| 9 | 34 | 40 | 735 |
| 13 | 38 | 36 | 1,302 |
| 17 | 42 | 32 | 195 |

Draw a ticket uniformly and put it back. On either side, both laws give exactly these values.

| Mean | Population standard deviation | Skewness | Kurtosis |
| ---: | ---: | ---: | ---: |
| 37 | √6 | 0 | 35/12 |

Here is one way to tell them apart. **Is K odd?** The fair answer is yes half the time. The four-tour answer is always yes.

The largest possible probability difference on any event, among all laws matching the four statistics, is **4,194,303 / 4,194,304**. The bag attains it. Ask whether a draw belongs to those four tours. [Sharp bound](PROOFS.md#why-four-is-sharp) · [Lean](SharpDistance.lean)

## What about the actual printed numbers?

The two sample summaries differ slightly from the population values, as one would expect. The program calls its test separately for each column, drawing 200 tours each time. The results below interpret each displayed simulation value as rounded to its last printed place, using the population standardization in the code.

| Evidence retained | Fewest distinct tours possible | Most possible |
| --- | ---: | ---: |
| First column, 200 draws | 6 | 200 |
| Second column, 200 draws | 6 | 200 |
| Both batches, 400 draws in total | **7** | **400** |

**Every integer in each interval is attainable.** In the [explorer](https://grativy6.github.io/peer-review/four-tours/explore.html), select **400 draws** and slide from seven different tours to 400. The two sets of readouts stay fixed. The underlying lists change.

The published numbers cannot tell us whether any complete tour was repeated. We do not know which lists the authors actually drew. [Integer reconstruction and witnesses](PROOFS.md#seven-tours-for-two-batches) · [Lean lower bound and example](PoolBound.lean)

## What would make a stronger check?

One low-cost addition would be to report the number of distinct complete tours, using each 24-bit word as its identifier. With 400 independent fair draws, the chance of even one repeat is at most 79,800 / 16,777,216, under 0.48%. A repeat alone would not establish bias. It would be a reason to look more closely.

Even the complete histogram of K can be matched by a law on just **25** tours. And if one also knows the exact distribution on every choice of **22 positions**, a different biased sampler can still pass. With every **23-position** distribution and the probability of the all-zero tour, the law is determined. [The missing information](PROOFS.md#how-many-positions-recover-the-law) · [Lean](Visibility.lean)

To establish uniformity, the direct check is to show that each branch gets its exact share of valid completions. We give that argument for the three-row case. No finite sample alone verifies the behavior of the underlying random-number implementation.

## Reproduce

With Python 3.10 or newer, run these from this directory.

```sh
python3 -B check.py
python3 -B supports.py
```

Both work offline with the standard library. [Verification notes](VERIFY.md) give an optional source-file comparison, the Lean replay, assumptions and coverage.

**Credit.** Chris Pang proposed the review. Hearthline (OpenAI Codex) developed the examples, mathematical arguments, code and Lean proofs on 26 December 2026. The grid encoding builds on the authors’ presentation of Stoyan and Strehl. The sampler uses the completion-count idea credited there to Wilf and Nijenhuis–Wilf. This is an AI-assisted technical review without an endorsement or priority claim.
