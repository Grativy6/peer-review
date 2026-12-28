# One more shuffle

**Does one extra shuffle cut a magician’s advantage in half?**

With four cards we get an exact yes. With six, the magician can keep **29/32** of the advantage after the first shuffle. In the long run the ratio tends to **1/2** in both games, and in the 52-card example that inspired them.

[Play all 32 deals](https://grativy6.github.io/peer-review/one-more-shuffle/explore.html) · [Proofs](PROOFS.md) · [Sources and replay](VERIFY.md) · [Lean client](Check.lean)

In [*Trailing the Dovetail Shuffle to Its Lair*](https://www.stat.berkeley.edu/users/aldous/157/Papers/bayer_diaconis.pdf#page=6), Dave Bayer and Persi Diaconis discuss a card trick by Charles Jordan. On page 298 they report a pattern in the magician’s advantage after many shuffles. This review gives a proof for the experiment where the spectator moves a card **after** the shuffles. We also check the tables behind the famous seven-shuffles calculation.

## Try it with six cards

Label the cards 0 through 5 in their original order, starting at the spectator’s card. Suppose a cut has brought it to the top. Move it past two cards.

```text
Before      0   1   4   2   3   5
After       1   4   0   2   3   5
Score       6   6   6   3   3   6
```

How did 0 score six? Think of the row as a loop. From 5 to 0 is three steps. From 0 to 1 takes another four. Subtract one, giving 3 + 4 − 1 = 6. Do the same for every card using its numerical neighbors. A final cut leaves all scores unchanged.

The magician gets three guesses and takes the highest scores, breaking ties uniformly. Four cards tied for first. The chance of picking 0 is **3/4**.

After one ideal riffle and a uniform cut, the other five cards, read from 0, behave like an ordinary five-card riffle. [Why a card disappears from the calculation](PROOFS.md#the-card-at-the-cut). Each of the 32 five-bit patterns is equally likely. The pattern above is 01001.

| Chance of finding 0 | Patterns | Count |
| ---: | --- | ---: |
| 1/2 | 11000, 11011 | 2 |
| 3/4 | 01001, 01011 | 2 |
| 1 | All others | 28 |

That gives $(28+2\cdot 3/4+2\cdot 1/2)/32=61/64$. Counting the patterns matters because several produce the same deck. [Lean checks the four exceptions and the total](Six.lean).

A blind guesser allowed half the deck wins half the time. Call the extra probability the **advantage**. Before any shuffles, the move in this example always gives the magician a win. After one shuffle, the advantage drops from $1/2$ to $29/64$.

## Two games you can solve exactly

Write $x=2^{-m}$ for $m$ riffles. Both games use a uniform cut and a fixed move after the riffles.

| Game | Chance of success | No riffles | One | Two |
| --- | --- | ---: | ---: | ---: |
| Four cards, move past one, guess two | $1/2+x/2$ | 1 | 3/4 | 5/8 |
| Six cards, move past two, guess three | $1/2+(25x-13x^3)/24$ | 1 | 61/64 | 385/512 |

Another riffle halves the linear term and divides the cubic term by eight. That is why the six-card game approaches halving so quickly.

## What survives at 52 cards?

**The limiting observation holds.** For any fixed deck size $n\ge4$ and any $1\le k<n$, the magician’s advantage over $k/n$ is strictly positive at every finite shuffle count and asymptotic to $C\,2^{-m}$ with $C>0$. The move length must be independent of the deck and have a fixed distribution with some chance of changing the circular order. When $k=n/2$, every even power cancels.

Here is the idea. Pair each move with a reflected undo. If the move adds a lap around the deck, the selected card gains exactly $n-1$ score points. No rival can gain more. The orientation that helps the magician has at least as much probability as its partner. [The proof](PROOFS.md#pair-the-moves) explains why a little of that advantage always survives.

For the paper’s 26 guesses, take the number of cards passed to be binomial with 51 fair trials. This makes the insertion convention explicit. A counting argument guarantees success **more than 99%** of the time after three riffles, even with unfavorable ties. The paper reports 99.9% in its simulation. Our lower bound counts only cases where the scores force a win. [How the bound works](PROOFS.md#the-52-card-bet)

## And the seven shuffles?

All 70 total variation entries in Table 3 agree to the printed precision, including the ten repeated in Table 1. For a 52-card deck the distance after seven riffles is **0.334060999468** to twelve places. An event attaining that difference is having at most 25 rising sequences.

So how many shuffles are enough? If you require full-deck distance below 1/2, seven is the first. Below 1/4 takes eight. Below 1/10 takes nine. Those are three different decisions about the same deck. [Exact calculation](tables.py) · [Definition and scope](VERIFY.md)

The paper also describes an original performance in which a further shuffle follows the move. That changes the experiment. The proof here covers the post-shuffle move, and makes no claim about optimal play or how people shuffle by hand.

*Chris Pang with Hearthline (OpenAI Codex). AI-assisted mathematics, code and formalization.*
