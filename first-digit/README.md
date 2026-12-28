# Turing and the first digit

**A machine has given you 100 measurements of a number. Can you print the first digit yet?**

[Try the two printers](https://grativy6.github.io/peer-review/first-digit/explore.html) · [Read the proofs](PROOFS.md) · [Sources and replay](VERIFY.md) · [Use the Lean results](Check.lean)

Each report gives a closed interval that contains the number. The first is $[3/8,5/8]$. Each subsequent report halves the width. A hundred reports in, the midpoint is still $1/2$.

You have ink, paper and no eraser.

## Make a guess

Print **0** after the binary point. I can center report 101 on $1/2+2^{-104}$ and keep that new midpoint forever. Every interval fits inside the previous one. The correct first digit is **1**.

Print **1** and I can shift the midpoint just as far to the left. Now the correct first digit is **0**. Neither answer depends on how you write exactly one half.

You could wait. But if the midpoint stays put, you face this choice at every finite stage.

## Turing gives you the whole program

Alan Turing spotted a problem with the definition on [page 233 of his original paper](https://theory.stanford.edu/~trevisan/cs103-14/turing.pdf#page=4). In [his correction, pp. 545–546](https://uvatoc.github.io/docs/bugfix.pdf#page=2), he separated two promises.

* For each qualifying program that computes tighter and tighter rational bounds, **there exists** a machine that prints the number in binary.
* **One compiler** can take any such program and produce a machine that prints the number in binary.

The first holds classically. The second fails. The difference survives even if every number in the test has a terminating binary expansion. A printer exists for each one. A compiler that always chose correctly would decide an undecidable question about the program it was handed.

Our test also lets the printer use either spelling of half, $0.1000\ldots$ or $0.0111\ldots$. Even that freedom fails. [Why reading the source code can’t save it](PROOFS.md#what-if-you-can-read-the-program).

## Give the printer a different alphabet

On [page 546](https://uvatoc.github.io/docs/bugfix.pdf#page=3), Turing credits Brouwer for an idea. Let the two choices overlap.

Fix the integer header at zero. Print a plus or minus in front of each successive weight $2/3,4/9,8/27,\ldots$ and add the signed terms. A first minus leaves room to finish anywhere in $[-2,2/3]$. A first plus leaves room anywhere in $[-2/3,2]$.

**Both choices work for the entire first report.** You can commit to a sign and still be right whichever side of halfway the future reveals.

## Two tapes from the same measurement

At report 100 the width is $2^{-101}$. Here is what we can promise before another report arrives.

| What must the printer handle? | How much can it print? |
| --- | --- |
| Ordinary binary, this window around half | Zero fractional digits |
| Turing’s signed tail, **every** window of that width in $[-2,2]$ | Exactly 174 signs guaranteed |
| Turing’s signed tail, **this** window around half | Exactly 176 signs possible |

Try **a new tape at sign 173** in the [experiment](https://grativy6.github.io/peer-review/first-digit/explore.html). Both runs begin with the same 172 signs.

| Choice after sign 172 | Total | Can you keep going? |
| --- | ---: | --- |
| `+−` | 174 | Neither next sign covers the whole report. |
| `−+++` | 176 | The whole report fits. Every 177-sign range is too small. |

The first tape always moved toward the midpoint. Every decision it made was safe. Changing one earlier decision on a fresh tape lets us write two more signs.

**Two is the most that planning can ever buy here.** For any fixed window in the signed range, if some tape can safely print $k+2$ signs, the midpoint rule can safely print at least $k$. The same two endings show the full gap even on an empty tape. [Check it by hand with four signs](PROOFS.md#the-four-sign-example) · [Lean proof](Gap.lean).

A longer string here buys flexibility. The measurement is equally precise in both runs. A signed place shrinks the remaining range by a factor of $2/3$, so 176 signs carry far less precision than 176 ordinary binary places.

**Verdict.** Turing’s correction works. The exact width guarantee, the two tapes and the question of how fast a robust printer can shrink its range are tests we brought to it. [The design rule under which two thirds is sharp](PROOFS.md#why-two-thirds).

*Chris Pang with Hearthline (OpenAI Codex). AI-assisted analysis, demonstration and formalization.*
