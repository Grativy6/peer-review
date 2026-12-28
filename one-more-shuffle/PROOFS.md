# Why the edge halves

[Read the review](README.md) · [Play the six-card game](https://grativy6.github.io/peer-review/one-more-shuffle/explore.html) · [Verification](VERIFY.md)

## Statement

Start in order with $n\ge4$ distinct cards. Make $m\ge0$ independent Gilbert–Shannon–Reeds riffles. Cut uniformly to choose the top card. Remove it and put it back after $J$ of the remaining $N=n-1$ cards. A final cut is allowed. The distribution of $J$ on $0,\ldots,N$ is fixed independently of the deck, the choice of card and $m$. Give positive probability to at least one $0<j<N$.

For each label $i$ modulo $n$, let $d_i$ be the positive clockwise distance from $i$ to $i+1$. Use the Bayer–Diaconis score $s_i=d_{i-1}+d_i-1$. The magician picks the $k$ largest scores with ties resolved by a uniform random priority order, $1\le k<n$. Write $P_k(m)$ for the chance of including the selected card.

**Theorem.** There is a polynomial $F_k$ with $P_k(m)=k/n+F_k(2^{-m})$, $F_k(0)=0$ and $F'_k(0)>0$. The advantage $F_k(2^{-m})$ is positive for every finite $m$. Moreover

$$
F_{n-k}(x)=-F_k(-x).
$$

In particular the ratio of successive advantages tends to $1/2$. For $k=n/2$, the advantage is $C2^{-m}+O(2^{-3m})$ and the ratio is $1/2+O(4^{-m})$. Constants may depend on the fixed game.

The paper [observes the limiting behavior](https://www.stat.berkeley.edu/users/aldous/157/Papers/bayer_diaconis.pdf#page=6) for the 52-card trick. We give the argument and extensions below. No rate for a growing deck is intended.

## The card at the cut

Put $a=2^m$. An $a$-shuffle of $n$ cards can be generated with $n$ independent uniform digits in $0,\ldots,a-1$, one per **output position**. Rank the keys (digit, position) in increasing order. The card in each position is its rank, starting at zero. For a binary word, zeros take the first packet and ones take the second. Each pattern has probability $2^{-n}$ by the binomial cut and uniform interleaving. Inverting gives a stable sort by independent bits. Repeating the inverse sorts gives one stable sort by the assembled digits, since each new bit is fresh conditional on all earlier sorts. Invert back to obtain the stated forward law.

Choose position $p$ uniformly, independently. Start reading the circle there and give the card at $p$ the new label 0, shifting every face label by the same amount modulo $n$. This preserves all the scores up to relabeling. Denote the remaining list by $X$.

**Claim.** $X$ is exactly an ordinary $a$-shuffle of $1,\ldots,N$.

Condition on $p$ and its digit $u$. At offset $j$ from the pivot, $1\le j\le N$, the old position is $p+j-bn$ with wrap bit $b\in\{0,1\}$. If the old digit was $c$, use the new digit

$$
c'=(c-u-b)\bmod a.
$$

Indeed the original key encoded as an integer was $cn+p+j-bn$. Subtract $un+p$ and reduce modulo $an$. The new key is $c'n+j$, strictly between 0 and $an$. Sorting these keys is exactly reading the old ranks cyclically from the pivot. Each digit translation is a bijection conditional on $p,u$. The other digits therefore remain independent and uniform. This proves the claim. [Lean checks the translation, its inverse and the key interval](Budget.lean).

In particular we have identified the joint law seen **from the selected card**. We have changed both the starting position and the origin of the face labels. A uniform rotation of the positions alone does not perform both operations.

## The weight of a circle

For $X$ write $w(X)=\sum_i d_i/n$. This is the number of laps made following successive face labels. Each gap is a difference of positions, plus $n$ precisely at a descent in the list of positions. The differences telescope. With 0 first, the final step to 0 contributes one descent. Thus $w$ equals one plus the number of descents in the position list of $1,\ldots,N$.

In face order the digits must be weakly increasing and must rise strictly at each of those $w-1$ descents. Subtract the compulsory rises. Stars and bars, as in [Bayer–Diaconis, Theorems 1 and 3](https://www.stat.berkeley.edu/users/aldous/157/Papers/bayer_diaconis.pdf#page=9), gives the mass of each individual $X$.

$$
W_w(a)=a^{-N}\binom{a+N-w}{N}
=\frac{1}{N!}\prod_{r=1}^{N}(1+(r-w)/a).
$$

Use zero when the upper index is too small. The product then has a zero factor. This also proves $w\le a$ on the support. We will use $\sum_i s_i=n(2w-1)$, obtained by counting each gap twice.

## Pair the moves

Fix a slot $j$. From now on $X$ always omits the initial 0. Reinserting 0 after $j$ cards, then reading from it, rotates the list left by $j$. Call this operation $T$. Write $h_k(X)$ for the chance that 0 belongs to the top $k$ in $(0,X)$, averaging over priorities. Before moving it, a uniform choice of the card gives

$$
\sum_X W_{w(X)}(a) h_k(X) = k/n.
$$

Indeed the guessed set on the original circle has size $k$, independent of which card will be selected. The scoring rule ignores a final cut.

Let $R$ reverse the list and replace each remaining label $i$ by $n-i$. This reverses both the direction of travel and the order of face labels. It preserves $w$ and $h_k$, and $TRT=R$. Pair the move $X\longrightarrow TX$ with $R(TX)\longrightarrow RX$. Both use **the same slot**. The pairing is an involution, so no symmetry of the insertion law is needed.

Set $\Delta h=h_k(TX)-h_k(X)$ and $\Delta w=w(TX)-w(X)$. The paired contribution to the advantage is

$$
(W_{w(X)}-W_{w(TX)})\,\Delta h .
$$

Pairs with equal winding contribute zero, including fixed points. The next step shows every other pair has an orientation with $\Delta w=1$ and $\Delta h\ge0$.

## Why the ranking can only improve on a rise

Number the places in $X$ from 1 to $N$. Let $l$ be the position of 1 and $r$ the position of $N$. Moving 0 across $j$ cards changes the two comparisons touching 0. All other comparisons in the linear list keep their order before we rotate it back. Consequently

$$
\Delta w=\mathbf{1}_{l\le j}-\mathbf{1}_{r\le j},\qquad
s_0(TX)=N+l-r+N\Delta w .
$$

For example, in the unrotated display after insertion, the position of 0 is $j$ and the position of an old card at $t$ is $t-\mathbf{1}_{t\le j}$, using zero-based positions for that display. The gap from $N$ to 0 wraps just when $r>j$, and the gap from 0 to 1 wraps just when $l\le j$. This gives both identities.

On a rise the marked score gains $N$. Any gap with neither endpoint moved changes by at most one. A gap touching 0 can grow by at most $n-2$, since it lies between 1 and $n-1$. Each rival has at most one such gap, so no rival gains more than $N$. Keep the same priorities across the two displays. Every rival ahead of 0 afterward was already ahead beforehand. Averaging over priorities proves the claim, including boundary ties. [Lean proof](CardRank.lean)

## An exact polynomial with a positive first term

Write $D=n-2$. For each lower winding $w=1,\ldots,D$ sum $\Delta h$ over the moves with $\Delta w=1$ starting at winding $w$. Average this sum over the law of $J$. Call the result $A_{k,w}$. There is exactly one upward orientation in each nonflat pair. No further factor of two or of $n$ is needed.

Pascal’s identity gives $W_w-W_{w+1}=a^{-N}\binom{a+D-w}{D}$. With $x=1/a$ we obtain

$$
F_k(x)=\frac{x}{D!}\sum_{w=1}^{D} A_{k,w}
               \prod_{r=1}^{D}(1+(r-w)x).
$$

Every $A_{k,w}$ is nonnegative. In the ordered circle all scores are 1. Every interior move adds a lap, gives 0 a score of $n$ and leaves no higher score. The mean score is now 3, strictly below $n$. If $t$ cards tie at the top, $t<n$ and $\min(1,k/t)>k/n$. Hence $A_{k,1}>0$. The corresponding binomial is positive even at $a=1$, so the edge is strictly positive for every finite shuffle count.

In particular $C=F'_k(0)=\sum_w A_{k,w}/D!>0$. Dividing $F_k(x/2)$ by $F_k(x)$ and taking $x$ to zero proves the halving limit. [Lean checks the finite pairing identity and the polynomial argument for paired data](Riffle.lean).

## Why the square term vanishes for half the deck

Let $B$ reverse the positions while keeping the labels unchanged. Each gap becomes $n-d_i$, so $w$ becomes $n-w$ and $s_i$ becomes $2(n-1)-s_i$. Uniform tie breaking gives $h_{n-k}(BX)=1-h_k(X)$.

For each upward move take $B(TX)\longrightarrow BX$. This also uses slot $j$ and goes upward. Its lower winding is $N-w$ and its gain for $n-k$ guesses is the original gain for $k$. This bijection gives $A_{n-k,N-w}=A_{k,w}$. Replacing $r$ by $N-r$ in the product now proves $F_{n-k}(x)=-F_k(-x)$. At half the deck this is an odd polynomial. The ratio estimate follows by factoring out $x$ and using $C>0$.

The restrictions matter. For $n=3$ every card ties in either circular order. A move restricted to the two end slots preserves the circle. In both situations the advantage is zero and its ratio is undefined.

## Four cards and six cards

For four cards, $j=1$ and $k=2$, only the ordered list starts at $w=1$. Its gain is $1/2$. Reflection gives $A_{2,2}=A_{2,1}=1/2$, hence $F_2=x/2$.

For six cards, $j=2$ and $k=3$, the following table groups all $5!$ lists. Give each list 60 times the probability of guessing 0 after the move. Sixty is divisible by every possible tie size.

| Initial $w$ | Lists | Total credits |
| ---: | ---: | ---: |
| 1 | 1 | 60 |
| 2 | 26 | 1470 |
| 3 | 66 | 1980 |
| 4 | 26 | 90 |
| 5 | 1 | 0 |

Multiply each credit total by $W_w$ and divide the sum by 60. The result is $1/2+(25x-13x^3)/24$. [Lean enumerates the lists, simplifies their weighted sum and counts the 32 binary deals separately](Six.lean).

## The 52-card bet

Take $n=52$, $k=26$ and $J\sim\mathrm{Binomial}(51,1/2)$. This is our interpretation of a binomial insertion position in the simulation on page 298. The halving theorem also works for other independent fixed insertion laws with interior mass.

**A quick bound.** In the rebased word, insist that the first $j$ digits include a zero and the last $51-j$ include an $a-1$. Then $l\le j<r$ and the selected score is at least 52. The final winding is at most $a+1$. When $a\le8$, the total of all scores is at most $52\cdot17$, so even 27 cards at 52 would exceed it. The magician must succeed.

The two blocks are independent given $j$. Averaging $(1-q^j)(1-q^{51-j})$ with $q=1-1/a$ gives the lower bound

$$
1-2\left(1-\frac1{2a}\right)^{51}+
  \left(1-\frac1a\right)^{51}.
$$

It exceeds 0.9977 after two riffles and 0.9267 after three. In particular, an exact halving at every step in this 52-card game would be impossible even starting with a perfect score.

**A stronger count.** Classify words by their alphabet span $b=\max-\min+1$, the first minimum position $l$ and the last maximum position $r$. These are exactly the two face positions used above. For $b=1$ the $a$ constant words have $l=1,r=51$. Otherwise choose the minimum in $a+1-b$ ways. For each such choice the number of words with these endpoints is

$$
\begin{cases}
(b-1)^{N-1+l-r} b^{r-l-1} & l<r,\\
(b-1)^{N-1+r-l} (b-2)^{l-r-1} & r<l .
\end{cases}
$$

Before the first minimum exclude that digit. After the last maximum exclude that digit. If the intervals overlap, exclude both in the overlap. Endpoint digits are fixed. Empty intervals contribute 1.

The initial winding is at most $b$ by the digit argument. The sum of all scores minus one per card is therefore at most $2n(b+\Delta w-1)$ after the move. If

$$
(k+1)(s_0(TX)-1)>2n(b+\Delta w-1),
$$

there cannot be $k$ other cards scoring at least as much. Count only these forced wins, weighting slots by $\binom{51}{j}$. Divide by $2^{51}a^{51}$. [Exact code](odds.py) · [Lean score budget](Budget.lean)

**Count the actual laps.** The span can exceed the winding. To avoid this loss, fix $l,r$ and let $T_d$ count words using all of an ordered alphabet of size $d$. Track the first minimum and last maximum as the word grows, starting at $(d,l,r)=(1,1,1)$. Append an old symbol in $d$ ways. Only the maximum updates $r$. Or insert a new rank in $d+1$ ways. Only the two extremes change an endpoint, setting $l$ or $r$ to the new position. Removing the last symbol and closing any gap in the alphabet reverses the step.

Let $M_w$ count permutations with the prescribed endpoints and winding $w$. In the sorted list of $N$ keys, separate the $N$ cards into $d$ nonempty runs of equal digits. The $w-1$ descents force cuts, leaving $N-w$ optional boundaries. The first minimum and last maximum are exactly the positions of faces 1 and $N$. Hence

$$
T_d=\sum_{w=1}^d \binom{N-w}{d-w}M_w .
$$

The diagonal is 1. Solve in increasing order, then weight each $M_w$ by $\binom{a+N-w}{N}$. Apply the same sufficient test using $w$ in place of $b$. This counts every endpoint and winding triple exactly. To recover the previous span count independently, choose the two extreme letters and any $d-2$ of their $b-2$ interior letters. Treat constant words separately. [Second calculation](windows.py)

| Riffles | Span bound | Winding bound | Published simulation, Table 2 |
| ---: | ---: | ---: | ---: |
| 2 | 0.999999342270 | 0.999999342273 | 1.000 |
| 3 | 0.990017514969 | 0.990257736693 | 0.999 |
| 4 | 0.543164310407 | 0.722003723818 | 0.975 |

The two bounds are rounded down to twelve decimal places. The last column gives the paper’s reported values to three places.

The bounds use a sufficient condition only. A large gap between a bound and a simulated rate measures what this count leaves undecided. Matching or exceeding a bound cannot validate the underlying simulation.
