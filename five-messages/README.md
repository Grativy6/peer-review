# Shannon’s fifth message

**What must the receiver remember between two uses of a noisy channel?**

With two bits of memory, the best decoder of Shannon’s five messages gets 19 out of 20 equally likely histories right. For zero error, the first reader needs five distinct states, costing three fixed-width bits. Change when a question can be asked and **a one-bit reply** can suffice.

[Try the 20 histories](https://grativy6.github.io/peer-review/five-messages/explore.html) · [Proof and decoding rules](PROOFS.md) · [Sources and replay](VERIFY.md) · [Lean examples](Check.lean)

## The channel

Claude E. Shannon’s [1956 paper, Figure 2, page 9](https://homepages.cwi.nl/~schaffne/courses/infcom/2014/Shannon_zeroerror.pdf#page=2) gives a five-letter channel. Number its outputs from top to bottom. Send a digit and either the same digit or its clockwise neighbor arrives. The neighbor of 4 is 0.

One use can distinguish at most two messages with certainty. For example, 0 can arrive as 0 or 1, while 2 can arrive as 2 or 3. Using this pair twice gives the four messages 00, 02, 20 and 22.

Shannon found a way to send **five**.

| Sent pair | Possible first readings | Possible second readings |
| --- | --- | --- |
| 00 | 0, 1 | 0, 1 |
| 12 | 1, 2 | 2, 3 |
| 24 | 2, 3 | 4, 0 |
| 31 | 3, 4 | 1, 2 |
| 43 | 4, 0 | 3, 4 |

Every combination in a row is possible. No received pair belongs to two rows. **The construction checks out.** We also checked that five is optimal at length two. The ten possible five-word sets are rotations and reflections of the same arrangement.

## The missing history

Now put the two readings on separate desks. The first desk has to send a summary of its digit before the second one arrives. Only this summary and the complete second digit reach the decoder.

Suppose 0 and 1 share a label. Then these two histories collide.

| Sent | Received | Retained label | Second digit |
| --- | --- | --- | --- |
| 43 | 03 | 0 | 3 |
| 12 | 13 | 0 | 3 |

How about merging a different pair? [Every possible merge fails](PROOFS.md#why-five-distinct-labels-are-necessary). This holds for all ten optimal codes.

Under uniform messages and independent fair channel choices, there are 20 equally likely histories. These are the best success counts for an early summary of each size, keeping the original five-message zero-error requirement on the code itself.

| Available labels | 1 | 2 | 3 | 4 | 5 |
| --- | ---: | ---: | ---: | ---: | ---: |
| Best correct count | 10 | 16 | 18 | 19 | 20 |
| Success rate | 50% | 80% | 90% | 95% | 100% |

The percentages depend on the probability model. The zero-error requirement depends only on which histories are possible.

## Let the second desk ask

This time the first desk keeps its reading available. The second desk sees its digit, chooses one of a fixed set of questions, and gets a single reply. Both communications are internal to the receiver. The sender does exactly what Shannon described.

| Possible questions | Smallest number of reply labels | Fixed-width reply |
| ---: | ---: | ---: |
| 1, the same question every time | 5 | 3 bits |
| 2 | 3 | 2 bits |
| 3 or more | 2 | 1 bit |

For example, if the second digit is 0 or 1, ask whether the first digit is 0 or 1. For second digit 0 this separates 00 from 24. For second digit 1 it separates 00 from 31.

**Timing changes the price of the reply.** In the last row the first desk still needs access to its original reading, and the question has a cost of its own. With three question choices and a binary reply the total fixed-width budget is still three bits.

This receiver experiment is our extension. Shannon’s two uses and the later asymptotic capacity theorem remain intact. [Exact resource law](PROOFS.md#one-question-one-reply) · [Verification boundaries](VERIFY.md)

*Chris Pang with Hearthline (OpenAI Codex). AI-assisted analysis, demonstration and formalization.*
