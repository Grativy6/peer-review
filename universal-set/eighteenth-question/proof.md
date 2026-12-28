# One rung means one rung

[Start](README.md) · [Formal statements](Result.lean) · [Queries](Interview.lean) · [Certificates](Audit.lean)

Use two **disjoint** lists $x_1, …, x_n$ and $y_1, …, y_n$. There is exactly one atom for each pair. Write $+$ for $x_i ∈ y_j$ and $-$ for $y_j ∈ x_i$. A square passes if there are natural numbers $r_i,c_j$ such that $c_j-r_i$ in the integers is the sign in cell $(i,j)$, interpreted as $+1$ or $-1$.

The question concerns typing the written conjunction. In particular, a single assignment must work for all its atoms. A reader has no initial direction data, no signals from the time taken to answer, and no unrestricted summaries of many cells.

## Why rows or columns

Suppose one row contains both signs. Its two column levels are two units apart. Every row level has to be one unit from **both**, so every row level equals their midpoint. Thus each column has a constant sign. Conversely, if there is no mixed row, each row has a constant sign.

Both forms work. For constant rows give all columns level 1 and put each row at 0 or 2 as required. For constant columns exchange the roles. The two descriptions coincide precisely on the two uniform squares when $n ≥ 1$. Hence the exact count is

$$
2^n + 2^n - 2.
$$

This proves [shape](Grid.lean) and [census](Count.lean). For $n=17$ the result is 262,142.

## Why three can refute

An invalid square has a mixed row and a mixed column. Take their intersection. In its row, choose one opposite arrow. In its column, choose one opposite arrow. These three observations rule out both possible forms. They force a path of three steps with its endpoints in opposite banks. Some fourth atom between the endpoints is required, and neither direction works.

Any two observations of an actual square extend to a valid one. If their row indices differ, fill whole rows with their respective signs. If the row is shared, fill the columns. Repeating one cell adds no constraint. [Corner.lean](Corner.lean) gives the four-name example in the original syntax. [Audit.lean](Audit.lean) proves the general criterion and extension result.

## Why eighteen are enough and sometimes necessary

Record the diagonal $d_i$. A valid square is either $M_{ij}=d_i$ everywhere or $M_{ij}=d_j$ everywhere. If $d$ is uniform those are the same. Otherwise pick the first $j$ with $d_j ≠ d_1$ and ask for $(1,j)$. Its sign selects the answer.

For $n ≥ 2$, the count of valid squares exceeds $2^n$. Any deterministic plan of depth at most $n$ has at most $2^n$ leaves. A variable stopping time offers no extra signal. In [Interview.lean](Interview.lean), a stopped plan pads its transcript with a fixed bit. The proof shows that two runs of the same plan with equal padded replies have equal outputs. [Count.lean](Count.lean) supplies the lower bound even for an unrestricted fixed-length message.

## Why a sealed sheet costs more

Draw an undirected edge for each cell selected in advance, including all $2n$ names as vertices. **The sheet works exactly when this graph is connected.**

* If disconnected, give each component a bit, using both bits somewhere. Complete the square once by row bits and once by column bits. Every queried edge has equal endpoint bits. The completions agree on every reply. They differ somewhere, since otherwise every left and right bit would be equal.
* If connected, two row completions agreeing on the sheet must agree on every row, since every row is touched. The same holds for columns. In the mixed case one candidate uses row bits and the other column bits. Agreement propagates equality along edges. Both candidates are the same uniform square.

A connected graph on $2n$ names needs at least $2n-1$ edges. Taking the first row and the first column attains that bound. [Sealed.lean](Sealed.lean) proves this with an elementary bit count. One anchor colour and one equality flag per queried edge must encode every colouring. If two colourings have the same flags, the bit recording whether they agree at each vertex is constant across each queried edge. Connectivity and the anchor force agreement everywhere. Thus $2^{2n} ≤ 2^{1+|S|}$.

## Why every pass costs the whole square

Removing any cell from a complete square of size at least two leaves a connected query graph. Choose a row and a column avoiding that cell. Their cross still covers every name. By the previous paragraph, two valid squares agreeing off one cell are identical. Hence **every single flip of any valid input fails**.

Follow a checker down an accepting path. If one cell was never visited, flip it. The same replies lead to the same subsequent questions, the same stopping point and the same verdict. That verdict would now be wrong. Reading every cell suffices by the row-or-column test. [Plan.replay](Interview.lean) proves the path statement and [all_seen](Audit.lean) applies it.

## Edges of the result

At $n=1$ both squares are valid. One answer suffices for reconstruction and no question is required to decide validity. At $n=0$ there is one empty, valid square. A trusted sender allowed to inspect the entire input could report validity in one bit. The 289 lower bound charges direct cell reads.

The complete-square premise matters even when reporting a short failure. On the **three-atom input alone**, the displayed path has a level assignment. Requiring one more link is a new mathematical condition.
