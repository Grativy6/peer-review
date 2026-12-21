# One Edge, One Bit

**Review 03 · Christopher D. Pang with Hearthline · 21 December 2026**  
An independent technical note on [Written on the Wall II, conjecture 392f](https://github.com/google-deepmind/formal-conjectures/blob/280e5a84ca27025aa43f8cc96d3ff972b7f4a3d6/FormalConjectures/WrittenOnTheWallII/GraphConjecture392f.lean#L35-L77) in Google DeepMind’s *Formal Conjectures*.

[Try the offline explorer](https://github.com/Grativy6/peer-review/raw/refs/heads/main/one-edge-one-bit/explore.html) · [Graph construction](construction.md) · [Lean theorems](OneEdge/Cost.lean) · [Reproduce](#reproduce) · [Prior work](#prior-work)

Mark 87 vertices in a graph of 163 so that every unmarked vertex has at least two marked neighbors. No smaller set works. Cut one edge. **The very same 87 vertices are still optimal.** But the proposed upper bound drops from 162 to 86.

Five vertices change whether they count toward the bound even though their distances to every named vertex stay exactly the same. What extra information would let each vertex decide for itself whether it counts?

Give each observer its complete distance row and the full neighbor lists of vertices within a fixed radius. One message is broadcast to everyone. On connected simple graphs of maximum degree at most three, the answer depends sharply on how far out the lists go.

| Lists supplied | Worst-case shared message for exact classification |
|---|---|
| Through radius one | At least $\lfloor(n-4)/5\rfloor$ bits and at most $n$ bits for every $n\ge 9$ |
| Through any fixed radius $R\ge 2$ | One bit suffices for every size. Zero bits fail for some size at each fixed radius. |

The bit answers a question every vertex can use. **Does the graph have a leaf?**

## What the bound counts

For a finite connected simple graph $G$ on more than two vertices, let $A$ contain all vertices of minimum degree and $A_2$ all vertices of degree two. Write $N(S)$ for the union of the open neighborhoods of vertices in $S$. The term at issue counts

$$
X=\{v : |N(v)\cap N(A)|=1\}.
$$

In words, a vertex belongs to $X$ if **exactly one** of its neighbors has a neighbor of minimum degree. A qualifying neighbor counts once even when it touches several such vertices.

Let $\gamma_2$ denote the minimum size of a marked set satisfying the rule above, and let $\mu$ denote maximum matching size. The unrestricted conjecture proposes

$$
\gamma_2(G)\le F(G)=\mu(G)+\mu(G[N(A_2)])+|X|.
$$

[Earlier counterexamples](#prior-work) already establish falsity and unbounded shortfalls. Here we ask what a **single edge deletion** can do with the degrees bounded, both graphs connected, both matching numbers fixed and the same set optimal before and after.

| Quantity | Before | After |
|---|---:|---:|
| Minimum degree | 2 | 1 |
| Maximum degree | 3 | 3 |
| Minimum marked set | 87 | 87 |
| Whole-graph matching | 81 | 81 |
| Matching on the subgraph induced by $N(A_2)$ | 3 | 3 |
| Members of $X$ | 78 | 2 |
| Proposed upper bound | **162** | **86** |

The cut creates a single leaf. It becomes the entire minimum-degree set. All 78 old members of $X$ leave and two different vertices enter. The net decrease is 76. Of the 80 vertices that switch, 79 retain exactly the same neighbors.

**For every integer $d\ge 1$**, the [construction](construction.md) gives a pair on $30d+133$ vertices. The inequality holds before deletion and fails by exactly $d$ afterward. Every cut graph has one leaf and maximum degree three. An additive correction that depends only on these two numbers is constant across the family, so no such finite correction can work.

## What an observer can see

The vertex names are fixed across graphs. Observer $v$ knows its own name, the distance from $v$ to every named vertex and the complete neighbor list of each vertex at distance at most $R$ from $v$. The lists include edges that leave the boundary. A radius-one observer knows who its neighbors are and whom those neighbors touch. It may still lack the degrees of vertices two steps away.

The decoder may depend on the label set and the observer. It must work on every graph in the class. The encoder can inspect the whole graph and choose one fixed-length binary string. **All vertices receive that same string.** We require every answer to be correct. There are no computational limits or personalized messages. The [Lean definition](OneEdge/Broadcast.lean) calls this property `Fits`.

### Why zero bits fail

Let $a,b$ be the endpoints of the deleted edge. Assume the graph stays connected. Write $D(w)$ for an observer’s distance to $w$ **after** deletion. Its entire distance row stays fixed precisely when

$$
|D(a)-D(b)|\le 1.
$$

To see necessity, use the original edge and the triangle inequality on an unchanged row. For sufficiency, label every vertex by $D$. Along every surviving edge the label changes by at most one. If the restored edge also respects this condition, a walk from the observer to $w$ must take at least $D(w)$ steps. A shortest walk of that length already exists. This is the post-deletion form of the edge-monitoring test discussed [below](#prior-work).

In the [one-edge family](construction.md), the open path has three spacers and $m=3r+1$ sites. Each site supports a block. For a vertex at depth $h$ from site $s_{i+1}$, with zero-based cell index $i$, the two endpoint distances are

$$
i+3+h \quad\text{and}\quad 3r-i+h.
$$

Their difference is independent of depth. The surviving distance rows come from one central cell for odd $r$ and two for even $r$. For $r\ge5$, the site and four deepest vertices in each such cell switch membership in $X$. The first radius at which their neighbor lists expose the cut is the distance to the nearer endpoint, $\lfloor(3r+3)/2\rfloor+h$.

| Observers at $r=5$ | Endpoint distances | Last identical radius | First revealing radius |
|---|---|---:|---:|
| Site $s_7$ | 9 and 9 | 8 | 9 |
| $L_7,M_7,R_7,T_7$ | 13 and 13 | 12 | 13 |

At their respective last identical radii, all five see lists for exactly the same 115 named vertices. [Python](observations.py) checks this set equality and count. [Lean](OneEdge/Observers.lean) proves the general radius and membership statements.

Choose $r$ large enough to put the cut beyond any prescribed fixed radius. The same named observer then has identical inputs and opposite correct answers on the pair. No zero-bit decoder works uniformly over graph sizes. This argument gives a single distance row to the observer. An all-pairs distance matrix would reveal every edge.

### Why one bit works at radius two

Broadcast whether there is a leaf. If yes, look for vertices of degree one. Otherwise look for vertices of degree two. For each neighbor $w$ of the observer, check whether $w$ touches a vertex of the chosen degree. Return yes exactly when one neighbor qualifies.

Every degree used here can be read from a list within two steps. When the minimum degree is one or two, the rule implements the definition directly. The only other possibility is a cubic graph. Then the true count is three everywhere and the decoder’s count is zero everywhere. Both give the correct answer to “exactly one?” This last case explains why the algorithm recovers membership even though it need not recover the count.

This bit helps decide membership in $X$. The proposed inequality still fails on the cut graphs.

## The price of one less step

![In a 19-vertex graph three observers sit below three pairs of tips. Only the middle tips are joined. Observers A and C belong to X, while B does not.](branches.svg)

*Each dotted gap can be closed independently. The three observers keep their readings while their three answers range over all eight binary strings. Try the switches in the [offline explorer](https://github.com/Grativy6/peer-review/raw/refs/heads/main/one-edge-one-bit/explore.html).*

For $k\ge1$ start with a path $p_0,\ldots,p_{k+3}$. At each $p_{i+1}$, for $1\le i\le k$, attach four vertices with edges

$$
p_{i+1}v_i,\quad v_i a_i,\quad a_i x_i,\quad a_i y_i.
$$

Independently choose whether to join $x_i$ to $y_i$. The $k$ optional edges encode a binary string. The graph is connected, has $5k+4$ vertices and maximum degree three. The path ends guarantee minimum degree one.

1. **The readings stay fixed.** From each $v_i$, both tips of every branch lie in the same distance layer as each other. Joining them cannot shorten any distance from $v_i$. Only tips change neighbor lists, and every tip is at distance at least two from every observer.
2. **The answers vary independently.** The path neighbor of $v_i$ has no leaf neighbor. The fork $a_i$ has a leaf neighbor exactly when its two tips are separate. Thus $v_i$ belongs to $X$ exactly when its optional edge is absent.
3. **The message must distinguish all words.** If two words got the same message, the $k$ observers would give the same answer vector on both graphs. Some bit differs, so one answer must differ. Therefore at least $2^k$ messages are necessary, requiring at least $k$ bits.

Append zero to four vertices to the far end of the path to reach any order $n\ge9$, taking $k=\lfloor(n-4)/5\rfloor$. Sending the whole membership vector in a fixed label order always costs at most $n$ bits. This proves linear growth. We make no claim that the lower-bound constant is optimal.

## Prior work

- The [Formal Conjectures entry at 280e5a8](https://github.com/google-deepmind/formal-conjectures/blob/280e5a84ca27025aa43f8cc96d3ff972b7f4a3d6/FormalConjectures/WrittenOnTheWallII/GraphConjecture392f.lean#L35-L77) records the Graffiti.pc conjecture as open at that revision, alongside a separate [minimum-degree-at-least-two theorem](https://github.com/n1ghtr1der365/wowii-392f/tree/c6ce46213617f67fcc07b56b714fa36e8a322b57). The cut graph has a leaf. The restricted theorem stands. This review concerns the inequality as recorded, with no claim of a translation error.
- [Luke Ivers, PR 10388](https://github.com/google-deepmind/formal-conjectures/pull/10388) gives a 31-vertex counterexample and describes unbounded gaps. See also the [WOTMCCR proof](https://github.com/WOTMCCR/wowii-392f-lean/tree/e19233a800c74ff7690462540e36b52689d4c247), the [40-vertex example](https://github.com/jonatanjk/wowii-392f-disproof) and [shiroiyoru142857’s construction](https://github.com/shiroiyoru142857/wowii-392f/blob/c49d7dc00920450f0498f9e6facfa6be185cae7c/source/WOWII-392f-manuscript.tex#L46-L119). We reuse the nine-vertex block and its local lower bound. The earlier two-support family has increasing support degrees.
- Foucaud, Kao, Klasing, Miller and Ryan, [*Monitoring the edges of a graph using distances*, arXiv:2011.00029v2, Lemma 5](https://arxiv.org/pdf/2011.00029v2#page=4), characterize detection using the original distance layers. A monitored edge provides the farther endpoint’s unique step to the preceding layer. Our [endpoint test](OneEdge/Rows.lean) gives the equivalent condition in terms of distances after a connectivity-preserving deletion.

The focus here is the constrained pair and the shared information required to decide this particular predicate. We make no priority claim.

## Reproduce

The Lean proof uses Lean 4.34.1 and [Mathlib d13f23b](https://github.com/leanprover-community/mathlib4/tree/d13f23b723b8a846827a245b89c10fc7d3f11612). Use the checked-in manifest of the pinned Formal Conjectures checkout. Run the following in Bash from this review directory with Git, Python 3.10+ and a working Lean installation. Dependency downloads need network access.

~~~bash
set -e
proof="$PWD"
python3 test_bits.py
python3 observations.py
python3 check.py {1..12} 24 50

upstream=$(mktemp -d)
git clone --filter=blob:none --no-checkout https://github.com/google-deepmind/formal-conjectures.git "$upstream"
cd "$upstream"
git checkout --detach 280e5a84ca27025aa43f8cc96d3ff972b7f4a3d6
lake exe cache get
lake build +FormalConjecturesForMathlib.Combinatorics.SimpleGraph.Domination \
           +FormalConjecturesForMathlib.Combinatorics.SimpleGraph.Matching \
           +Mathlib.Combinatorics.SimpleGraph.Metric
lake env bash "$proof/check.sh"
~~~

If the pinned imports are already built and available on `LEAN_PATH`, run `bash check.sh` directly with the pinned toolchain on `PATH`. We used this route for the [recorded run](verification.txt). The script compiles 18 modules from source in a fresh directory with warnings as errors, checks [33 axiom lists](Audit.lean), then runs Lean’s own kernel replay via `leanchecker`. The checks expect only `propext`, `Classical.choice` and `Quot.sound`. The Python scripts use the standard library and supply no premises to Lean.

| Entry point | What to inspect |
|---|---|
| [Result.lean](OneEdge/Result.lean) | `switch`, `everyGap` and `noRepair` prove the pair, arbitrary exact shortfalls and the additive obstruction. |
| [Bridge.lean](OneEdge/Bridge.lean) and [Flips.lean](OneEdge/Flips.lean) | The concrete example and direct negation at universe zero, plus counts of changed memberships and unchanged neighbor sets. The bridge imports the underlying definitions without assuming the conjecture. |
| [Spine.lean](OneEdge/Spine.lean) and [Observers.lean](OneEdge/Observers.lean) | Endpoint distances, sharp radius, classification and failure of fixed-radius inference with zero bits. |
| [Broadcast.lean](OneEdge/Broadcast.lean) | The data, message model, leaf decoder and zero-bit obstruction. |
| [Branches.lean](OneEdge/Branches.lean) and [Hidden.lean](OneEdge/Hidden.lean) | Graphs encoding words, equal observations and recovery of each bit from membership. |
| [Cost.lean](OneEdge/Cost.lean) | `exactOneBit` and `radiusOneCost` state the two cost results. |
| [test_bits.py](test_bits.py) | All 8,054 connected labeled subcubic graphs of orders 3–6 and all 10,230 branch graphs for $1\le k\le10$ with five padding choices. |
| [observations.py](observations.py) and [check.py](check.py) | Breadth-first distance comparisons, exact optimization, and brute-force cross-checks through order five. |

**Contributors.** Christopher D. Pang directed the review and requested the formalization. Hearthline (OpenAI Codex) developed the paired construction and information arguments, wrote and ran the Lean and Python checks, and prepared the text and explorer. This is an independent technical review. [Bridge.lean](OneEdge/Bridge.lean) retains the notice for the adapted upstream statement. See the [upstream license](UPSTREAM-LICENSE.txt).
