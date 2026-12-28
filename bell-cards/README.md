# Seven or nine?

**I give you nine correlations, all three of Alice’s counts and the size of the deck. Can you tell me how often Bob got a plus?**

[Try the deck switch](https://grativy6.github.io/peer-review/bell-cards/explore.html) · [Read the Bell review](report.md) · [See the proof](proof.md) · [Replay the checks](VERIFY.md)

## The missing count

Each card carries six signs. Alice reads one of the first three. Bob reads one of the last three. Neither needs to know the other person’s setting. Every pair of settings uses the same uniform draw from the same deck, with duplicate cards counted separately.

Here are the average products of their signs, computed over all 16 cards.

| | Bob 1 | Bob 2 | Bob 3 |
| --- | ---: | ---: | ---: |
| Alice 1 | −7/8 | +3/8 | +3/8 |
| Alice 2 | +3/8 | −7/8 | +3/8 |
| Alice 3 | +3/8 | +3/8 | −7/8 |

Alice has eight pluses at each setting. **Bob can have seven or nine. He cannot have eight.**

<details>
<summary>Lay both decks on the table</summary>

| Alice’s signs | Bob’s signs | Deck A | Deck B |
| --- | --- | ---: | ---: |
| +++ | +++ | 0 | 1 |
| −−− | −−− | 1 | 0 |
| +−− | −++ | 2 | 3 |
| −+− | +−+ | 2 | 3 |
| −−+ | ++− | 2 | 3 |
| −++ | +−− | 3 | 2 |
| +−+ | −+− | 3 | 2 |
| ++− | −−+ | 3 | 2 |

To get Deck B, reverse every sign on every card in Deck A. Every product stays fixed. Alice’s eight pluses stay eight. Bob’s seven become nine.

One bit resolves the ambiguity. Did Bob have more than eight pluses at setting 1? That bit determines **every card multiplicity**. The proof rules out a third compatible deck.

</details>

Now put both decks together. Each observer gets sixteen pluses at every setting. All nine correlations stay exactly the same. **Thirty-two is the smallest deck that can do this with both observers balanced.** At that size the balanced deck is unique up to shuffling.

## Why these nine numbers?

In [John Bell’s 1964 paper](https://quantum.country/assets4/Bell1964.pdf#page=2), the singlet prediction is minus the dot product of the two measurement directions. Pick three coplanar directions 120° apart, used on both sides. That gives a target of −1 on the diagonal and +1/2 everywhere else.

No shared instruction deck reproduces the target. How close can one get if every cell matters? Measure the largest absolute error across the nine cells. The answer is **exactly 1/8**. The table above attains that error in every entry. The proof even pins down the entire optimal correlation table.

This review starts from [Bell’s approximation argument on pages 198–199](https://quantum.country/assets4/Bell1964.pdf#page=4). The three-setting device has a precedent in [N. David Mermin’s 1981 exposition](https://www.informationphilosopher.com/solutions/scientists/mermin/Mermin_Mysteries_Anyone.pdf#page=6), with the opposite color convention on one side. The worked example here asks what can be recovered from the closest local table.

## When one bit stops being enough

| Deck size | Possible plus counts at any one of Bob’s settings | Smallest fixed number of yes/no answers to identify the deck |
| ---: | --- | ---: |
| 16 | 7, 9 | 1 |
| 32 | 14, 16, 18 | 2 |
| 48 | 21, 23, 25, 27 | 2 |
| 64 | 28, 30, 32, 34, 36 | 3 |

With Alice balanced and the displayed table fixed, the size must be $16r$. There are exactly $r+1$ multisets of cards. A single **exact count** from Bob identifies the multiset at every size. One count can carry several bits.

**Scope.** These are exact averages of classical instruction cards. Recording full joint outcome frequencies would already reveal Bob’s counts. Reconstructing a multiset supplies neither the order of draws nor a history of a physical system. The error optimum is specific to these nine correlations. Bell’s incompatibility result stands.

*Chris Pang with Hearthline (OpenAI Codex) · Review 15 · 27 December 2026. AI-assisted mathematical review, formalization and exact checks. No priority claim.*
