# What the first reader must keep

[Review](README.md) · [Experiment](https://grativy6.github.io/peer-review/five-messages/explore.html) · [Verification](VERIFY.md)

Use arithmetic modulo 5. Each input $i$ can produce $i$ or $i+1$. Two inputs are confusable if they have a possible output in common. Here that means equality or adjacency on the five-cycle. Two words are confusable when both coordinate pairs are confusable, since the two uses have product support.

## Five is best at length two

Draw a five-by-five board of **sent** words. In any two adjacent rows combined, selected columns must be distinct and pairwise nonadjacent. There is room for at most two. Sum the five inequalities. Each selected word is counted twice, so at most five words can be selected.

At five, each inequality is an equality. If $a_i$ counts selected words in row $i$, then $a_i+a_{i+1}=2$. The cycle is odd, so all five row counts are one. The same holds for columns. Thus the selected words are $(i,f(i))$ for a permutation $f$.

Consecutive rows must move two columns clockwise or two counterclockwise. A change of sign would repeat the column from two rows earlier. Hence $f(i)=b+2i$ or $b-2i$. Each works. There are ten distinct labeled codebooks, counting sets of words with the two uses kept in order. [Channel.lean](Channel.lean) · [Codes.lean](Codes.lean)

For $f(i)=b+2i$ subtract $b$ from the second received digit. For $f(i)=b-2i$ send the second received digit $z$ to $b+1-z$. The extra 1 is needed because the channel increments clockwise. Either change restores Shannon’s output possibilities. This permits both directions of the transfer of receiver strategies.

## The observed board

From now on the **received** symbols index the board. Place the sent word in each cell. Dashes are impossible.

```text
                second digit z
                   0   1   2   3   4
first digit  0    00  00   —  43  43
     y       1    00  00  12  12   —
             2    24   —  12  12  24
             3    24  31  31   —  24
             4     —  31  31  43  43
```

## Why five distinct labels are necessary

Each first reading is compatible with two messages. Two different first readings have different candidate pairs. If we merge any two readings, the resulting group contains at least three possible messages. Each message can supply two second digits. Packing three disjoint pairs into five positions is impossible. So some second reading is compatible with two different messages after this merge.

Saving the original digit always works. If we restrict the early summary to two, three or four states, four messages remain achievable by coding 0 and 2 in each use. With just one state only the second digit is available, so the maximum is two.

## One question, one reply

Let the second reader choose a question $g(z)$ from $q$ names. The first sends $h(g(z),y)$ from $r$ names. The second knows $z$ and the reply, and can therefore also recover its own question. All maps are fixed deterministic functions. There is no feedback to the transmitter.

**Theorem.** For every optimal five-word codebook, exact decoding is possible if and only if

$$r\ge 2\qquad\text{and}\qquad qr\ge 5.$$

Every column contains two messages. Thus at least two replies are necessary, regardless of the number of questions.

For the product bound, mark five cells, one for each message $i$. Choose the received pair $(i+1,2i)$, corresponding to a clockwise move followed by no move. We claim that the five marks must have five different (question, reply) pairs.

Suppose two marks had the same pair. Up to exchanging their names, their message numbers are $i$ and $j=i+1$ or $i+2$. Look at column $2i$. The first mark is in row $i+1$, and it has to decode to $i$. Try the other marked row $j+1$ in this same column. It is either $i+2$ or $i+3$. Both rows are possible for the message $i+2$ because its second input is $2i+4$, which can move to $2i$.

The second reader still asks the question from column $2i$. That question was also used for the mark in row $j+1$, so the reply stays the same. The decoder sees identical data and would have to output two different messages. This proves the claim. [Questions.lean](Questions.lean)

### Rules attaining the bound

A five-digit string lists the labels for readings 0 through 4, in order. For instance, 00111 sends 0 on inputs 0 and 1 and sends 1 otherwise. First look up the question using $z$, then use the corresponding rule on $y$.

| $q,r$ | Question for each $z$ | Rule 0 | Rule 1 | Rule 2 |
| --- | --- | --- | --- | --- |
| 1, 5 | 00000 | 01234 | — | — |
| 2, 3 | 00011 | 00122 | 01110 | — |
| 3, 2 | 00112 | 00111 | 01100 | 00110 |

In each column, none of the possible reply labels is shared by different messages. These three plans cover every feasible budget by ignoring surplus labels. [Frontier.lean](Frontier.lean) gives the decoder tables, checks each plan on all possible pairs, and proves the general result.

## If one error is allowed

This part assumes uniform messages and independent fair choices of the two channel branches. It is a separate result for the ten originally zero-error codes. The 20 possible histories have equal probability.

An early summary partitions the five rows of the received board. In each group and column, guess the most frequent message among the occupied cells. No randomized guess can improve the average there.

Each represented column contributes one correct history, plus one more if a message occurs twice in that column. No message occurs more than twice in a column. Thus a group of one row scores four. A group of at least two rows represents every column. It scores five plus the number of columns with at least one repeated message.

| Group size | Maximum score | Reason |
| ---: | ---: | --- |
| 1 | 4 | One missing cell |
| 2 | 7 | Adjacent rows repeat one message in two columns |
| 3 | 9 | At most two adjacent row pairs, each contributing at most two columns |
| 4 | 10 | At most two correct histories per column |
| 5 | 10 | Same bound |

All five maxima hold for consecutive rows. A partition into consecutive blocks realizes the maxima simultaneously for any chosen sizes. Maximizing the sums gives $10,16,18,19,20$ correct histories with one through five labels. The maximizing block sizes can be taken to be $(5)$, $(2,3)$, $(2,2,1)$, $(2,1,1,1)$ and $(1,1,1,1,1)$.

[Exact enumeration](check.py) checks every partition and all ten placements. This average-error calculation is outside the Lean theorems.
