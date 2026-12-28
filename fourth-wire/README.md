# Von Neumann and the fourth wire

**Three computers take a vote. Who checks the voter?**

[Try the test bench](https://grativy6.github.io/peer-review/fourth-wire/explore.html) · [Proofs](PROOFS.md) · [Sources and replay](VERIFY.md) · [Lean examples](Check.lean)

A single copy gives 32 wrong answers in 128 trials. We run three copies and use a majority gate. The gate itself flips the vote 16 times in 128. Will the result beat a single copy?

Here are two machines. Inspect any three of their four error flags. You can have the entire joint histogram, including every coincidence. **Both machines pass every one of those independence checks.**

| Errors per 128 | Rig A | Full independence | Rig B |
| --- | ---: | ---: | ---: |
| Any one copy | 32 | 32 | 32 |
| Majority before the voter flip | 20 | 20 | 20 |
| Voter flips | 16 | 16 | 16 |
| Flips that correct a wrong majority | 3 | 2.5 | 1 |
| **Final output wrong** | **30** | **31** | **34** |

The entries are population rates scaled to 128. Rigs A and B can each be built from 128 equally likely cards. The independent model needs fractions at this scale.

Look at the rescues. Each costs the error budget twice if missed. You keep the wrong majority and spend the flip spoiling a correct answer elsewhere. Rig B gets two fewer rescues, so it makes four more mistakes.

## What von Neumann actually assumed

In [Figure 26 and equation (9)](https://fab.cba.mit.edu/classes/862.22/notes/computation/vonNeumann-1956.pdf#page=23), John von Neumann triplicates a network. Focus on one output. The three copies should all give the same bit. If the copy errors are independent with common probability $p$, and the voter independently flips with probability $e$, the output error is

$$
e+(1-2e)(3p^2-2p^3).
$$

**The formula holds.** Von Neumann explicitly chose independence on [page 62](https://fab.cba.mit.edu/classes/862.22/notes/computation/vonNeumann-1956.pdf#page=20). Our question is how much of that assumption a test can certify. The three copy errors really are mutually independent in both rigs. Even the voter passes a joint independence check with any two copies.

At $p=1/4$, full independence gives improvement for $e<3/22$. If all we have are the four three-flag tables, the sharp guarantee is $e<3/28$ in the range $0\le e\le1/4$. Our voter at $1/8$ lies between the two cutoffs. [Derivation and endpoint cases](PROOFS.md#the-guarantee).

## The fourth wire

Connect a recorder to the three physical copies and the final output. Keep all four readings together. Leave off the intended answer. Feed in equally likely zeros and ones, independently of the faults.

**Every one of the 16 possible readings has the same probability on both rigs.** Even an exact histogram of everything on the four wires leaves the question open. The missing bit is what the machine was supposed to say.

[Open the bench](https://grativy6.github.io/peer-review/fourth-wire/explore.html) and try test 01. Change the proportion of intended ones from 50% to 25%. The rigs separate. The counter marked **Match** lights up when the copies split and the output is 1, or when they agree and the output is 0. It separates these rigs twice as far as counting output ones. [Why this counter is optimal for the expected gap](PROOFS.md#the-best-counter).

## What if zeros and ones fail differently?

Test 02 gives you two new machines. Each has a fixed fault distribution for intended zero and another for intended one. We want to know how each would perform on a balanced job.

Try two input mixes. Count only the final ones per 128.

| Test | Rig A | Rig B |
| --- | ---: | ---: |
| 25% intended ones | 48 | 48 |
| 75% intended ones | 81 | 79 |
| **Balanced errors** | **64 + 48 − 81 = 31** | **64 + 48 − 79 = 33** |

The little subtraction works for any fixed pair of conditional output laws. It even works without the independence checks. **Any one mix can be fooled, and any two distinct known mixes suffice** in this model. The pair that fools a single test can depend on the mix you choose.

If the correct answer is available on each trial, compare directly. These tests address the case where the recorder retains only aggregate distributions. The population identities assume stable behavior across settings. Finite samples add uncertainty.

[Build the decks by hand](PROOFS.md#two-decks) · [Why one setting can always fail](PROOFS.md#one-mix-can-always-fail) · [Verification boundaries](VERIFY.md)

*Chris Pang with Hearthline (OpenAI Codex). AI-assisted analysis, demonstration and formalization.*
