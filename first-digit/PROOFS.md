# What ink commits us to

[The experiment](https://grativy6.github.io/peer-review/first-digit/explore.html) · [The review](README.md) · [Sources and checks](VERIFY.md)

Fix an integer header and subtract it. A prefix is **safe for a window** if every possible residual in that closed window has **some** infinite continuation after the prefix. The continuation may depend on the residual. This order of quantifiers is the point of [Tail.Finishes and Tail.Commits](Finish.lean).

## The four-sign example

Take Turing’s weights and measure everything in units of $1/81$. The first four moves are now 54, 36, 24 and 16. After the first two moves the remaining signs can add anything from $-72$ to $72$. After three moves the allowance is 48 and after four it is 32. The next section proves these allowances are exact.

Suppose the report is $[-10,54]$ in these units. Its midpoint is 22. Always stepping toward 22 takes the printer to 54, then back to 18.

| Tape | Center | Possible finishes | Covers the report? |
| --- | ---: | --- | --- |
| `+−` | 18 | $[-54,90]$ | Yes |
| `+−−` | −6 | $[-54,42]$ | Misses 54 |
| `+−+` | 42 | $[-6,90]$ | Misses −10 |
| `−+++` | 22 | $[-10,54]$ | Exactly |

So the first two choices were safe, yet neither next choice works. A different start reaches four. A fifth sign leaves a range of width $64(2/3)$ in these units, too short to cover 64. This tests the signed representation for a given window, independent of the original schedule of reports.

## What a prefix can still mean

Put $s_k=(2/3)^k$ and $C_k=\sum_{j=1}^k d_j s_j$ for $d_j\in\{-1,1\}$. The geometric series after position $k$ sums in absolute value to $2s_k$. Hence the possible finishes lie in

$$
I_k=[C_k-2s_k,C_k+2s_k].
$$

Both endpoints are attained. There are no gaps. With current center $C$ and radius $R=2s_k$, the two next centers are $C\pm R/3$, both with radius $2R/3$. Their intervals cover the parent. Given a target point, keep choosing a child containing it. The radii tend to zero, so the centers converge to that point. [Tail.finish_iff](Finish.lean) proves both directions, including the extension of the prescribed prefix.

If a whole window is inside the parent and its width is at most $2R/3$, move toward its midpoint, choosing plus on equality. For a midpoint at or above $C$, the left endpoint is at least $C-R/3$ and the right endpoint is at most $C+R$. This places the whole window inside the plus child. Reflect for minus.

## Exact block length

For $k\ge1$, **every** closed window in $[-2,2]$ of width at most $w$ admits a common $k$-sign prefix exactly when

$$
w\le 2(2/3)^k.
$$

**Sufficiency.** Apply the midpoint rule to the same window $k$ times. The last step imposes the smallest width allowance.

**Necessity.** Write $s=s_k$. The leftmost prefix, all minus, has center $-2+2s$ and right endpoint $-2+4s$. Changing any sign raises its center by at least $2s$, so every other prefix starts at or to the right of $-2+2s$. For $w>2s$ take the window

$$
[-2+2s-\varepsilon,\ -2+4s+\varepsilon].
$$

A sufficiently small positive $\varepsilon$ keeps it in range and its width below $w$. The right endpoint defeats all minus. The left endpoint defeats every other word. See [Tail.left_gap](Tails.lean) and [Tail.safe_block](Finish.lean).

## Two signs is the sharp loss

Fix a window and a header. If any prefix of length $k+2$ works, the width is at most

$$
4s_{k+2}=\frac{16}{9}s_k < 2s_k.
$$

So the midpoint rule works for at least $k$ signs, by the sufficiency argument above. Even an optimal choice for that same window can gain at most two signs over the midpoint rule. The four-sign example attains the bound. [Tail.within_two and Tail.exact_gap](Gap.lean) verify both claims. This comparison assumes one fixed report and a fresh tape. It says nothing about how often to sample a changing stream.

## Two long tapes

For the report $[1/2-2^{-102},1/2+2^{-102}]$ the width satisfies

$$
2(2/3)^{175}<2^{-101}\le 2(2/3)^{174}.
$$

That settles the uniform promise. To inspect particular tapes, define $P_0=0$ and set $P_{j+1}=3P_j+2^{j+1}$ for a plus, or $3P_j$ for a minus. The possible finishes, translated by $+2$, are exactly

$$
\left[\frac{2P_k}{3^k},\ \frac{2P_k+4\cdot2^k}{3^k}\right].
$$

Compare these endpoints with $(5\cdot2^{101}\pm1)/2^{102}$ by cross multiplication. [Tape.lean](Tape.lean) proves this test from the infinite continuation criterion. It stores the first 172 signs as bits in a natural number, first sign in the low bit. [check.py](check.py) reconstructs each of those choices with rational midpoint comparisons.

| Next signs after those 172 | Result of the endpoint test |
| --- | --- |
| `+−` | Both endpoints fit |
| `+−−` | Right endpoint outside |
| `+−+` | Left endpoint outside |
| `−+++` | Both endpoints fit |

Every 177-sign prefix has width $4(2/3)^{177}<2^{-101}$. This proves 176 is best for this window, even with full freedom to choose a new prefix. The simple midpoint rule suffices for the uniform guarantee. Planning can improve a particular answer.

## Why two thirds

Here is a design question of our own. A parent range has width $D$. Each of two answers leaves a set of diameter at most $c$. We require every subinterval of width at most $w$ to fit **entirely** in at least one answer. Allow arbitrary sets, with $0\le w\le D$.

The exact condition is $D+w\le2c$.

* If one answer contains both parent endpoints, $c\ge D$. Otherwise each answer must contain one endpoint. Whichever takes the centered interval of width $w$ must span at least $(D+w)/2$.
* Conversely, on $[0,D]$ take $[0,c]$ and $[D-c,D]$, clipping to the parent if necessary. Any qualifying interval extending past $c$ on the right must start at or above $c-w\ge D-c$.

Ask for tolerance $w=c/2$, one new radius. For $D>0$ this forces $c/D\ge2/3$. Turing’s scheme attains equality. Ordinary equal halves tolerate no positive width uniformly. Change the required tolerance and the bound changes. This is a local design constraint, with no claim of universal optimality or of Turing’s motivation. [TwoDoors.sharp and two_thirds](Split.lean).

## What if you can read the program?

In [the correction](https://uvatoc.github.io/docs/bugfix.pdf#page=2), (A) starts with rational bounds $a_n\le a_{n+1}<b_{n+1}\le b_n$ and $b_n-a_n<2^{-n}$ for positive $n$. They enclose a unique real. Classically, if that real is dyadic it has a finite binary spelling followed by zeros. Otherwise at any fixed binary depth the real has positive distance to the finite grid boundaries near it. Search until a report lies inside a single grid cell. This works at every depth. An algorithm to choose between the two cases was never supplied by that reasoning.

**The fixed convention.** Turing watches another machine for its first printed zero. Before a hit, $c_n=1/2$. If the first hit was at $m\le n$, set $c_n=1/2-2^{-m-3}$. The bounds are $c_n\pm2^{-n-2}$. At the change the midpoint moves only one quarter of the previous radius, while the radius halves. Each later center stays fixed. Every limit is dyadic. With trailing zeros at half, first fractional bit zero means a hit, and first bit one means no hit. A uniform compiler would therefore decide the printing question.

[Programs.lean](Programs.lean) uses the same arithmetic with a modern undecidable event, halting on input zero. From a code it effectively constructs a program for every finite report. A purported partial reader need work only on these valid descriptions. Composing the two would decide halting. The slider illustrates the finite-information problem. This reduction addresses a reader with access to the generating program itself.

**Both spellings allowed.** In [Fork.lean](Fork.lean) the test program, if it returns zero, shifts the limit **above** half by the same amount. Any nonzero result shifts it **below**. No result leaves it exactly at half. Every program still produces valid shrinking reports because the evaluator receives only a finite budget at each stage.

Suppose a reader works on every such description. Given a program $p$, construct the interval generator for $p$ and ask the reader for its answer. Kleene’s recursion theorem supplies $p$ whose output on zero agrees with that very answer. The reader must return, since the generator is valid. Either answer now puts the limit strictly on the other side. Returning a printer program instead also fails, because we could run it for its first bit. Compare [Hamkins’s related argument for addition](https://jdh.hamkins.org/alan-turing-on-computable-numbers/).

## Printing forever

Turing’s replacement uses a sign bit $i$, then $n$ ones followed by a zero, then bits $c_j$. Its value is

$$
(2i-1)n+\sum_{j\ge1}(2c_j-1)(2/3)^j .
$$

For a general real $x$, take the floor of the first report’s **midpoint** as integer header $h$. The first report has width below $1/2$, so $|x-h|<2$. The header need not equal $\lfloor x\rfloor$.

At signed position $j\ge1$, compare report $j$’s midpoint minus $h$ to the center already printed. Move toward that estimate. Its error is below $2^{-j-1}\le (2/3)^j$. Even if it suggests the wrong side of the center, the target is then in the overlap. The residual stays within $2s_j$ of the printed sum, tending to zero.

[Tail.uniform_stream](Bridge.lean) proves convergence of this rational rule for any common enclosed real with the width bounds. It needs no nesting once enclosure is given. This online rule consumes one report per sign. The block experiment instead asks how many positions one report can already settle.
