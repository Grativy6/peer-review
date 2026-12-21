# The same 87 vertices

[Review 03 · One Edge, One Bit](README.md) · [Pair theorem](OneEdge/Result.lean) · [Python checks](check.py)

The nine-vertex block and its local lower bound come from [earlier work on 392f](https://github.com/shiroiyoru142857/wowii-392f/blob/c49d7dc00920450f0498f9e6facfa6be185cae7c/source/WOWII-392f-manuscript.tex#L64-L119). This note explains how to attach the blocks so that one edge controls the bound while the graph stays connected and every degree is at most three.

## The quantity that moves

Write $\gamma_2(G)$ for the smallest size of a set $D$ such that every vertex outside $D$ has at least two neighbors in $D$. Write $\mu$ for maximum matching size. Let $A$ be the set of minimum-degree vertices, $A_2$ the set of degree-two vertices, and $N(S)$ the union of open neighborhoods of members of $S$. In particular, $N(S)$ can meet $S$.

$$
B=N(A_2),\qquad X=\{v:|N(v)\cap N(A)|=1\},\qquad
F(G)=\mu(G)+\mu(G[B])+|X|.
$$

Conjecture 392f proposes $\gamma_2(G)\le F(G)$ for connected simple graphs of order greater than two. After deletion, one leaf becomes the *entire* minimum-degree set. Vertices far from the deleted edge stop contributing to $X$ even though all of their incident edges are unchanged.

## The pair

For any integer $r\ge1$, put $m=3r+1$. Start with the path in this order

$$
z_3,\ z_2,\ z_1,\ s_1,\ s_2,\ \ldots,\ s_m.
$$

At each $s_i$ attach a fresh copy of the following block by the single edge $s_i h_i$. Start with $K_{3,3}$ on parts $\{a,L,M\}$ and $\{b,R,T\}$. Replace the edge $ab$ by the four edges of the path $a,x,h,y,b$. Call $h$ the port. Subscripts identify the copy.

This gives the **open** graph $G_-$. Add the edge $z_3s_m$ to get the **closed** graph $G_+$. Both graphs have $10m+3$ vertices and maximum degree three. All copies remain attached when we remove the edge. The closed graph has minimum degree two. The open graph has one leaf, $z_3$. In the Lean code, $s_1$ has index 0 and the closed graph uses the flag `true`.

| Quantity | Closed $G_+$ | Open $G_-$ | Closed at $r=5$ | Open at $r=5$ |
|---|---:|---:|---:|---:|
| $\gamma_2$ | $5m+r+2$ | $5m+r+2$ | 87 | 87 |
| $\mu$ | $5m+1$ | $5m+1$ | 81 | 81 |
| $\mu(G[B])$ | 3 | 3 | 3 | 3 |
| $\lvert X\rvert$ | $5m-2$ | 2 | 78 | 2 |
| $F$ | $10m+2$ | $5m+6$ | 162 | 86 |

The closed graph satisfies the bound. On opening, the bound falls by $5m-4$ and the shortfall $\gamma_2(G_-)-F(G_-)$ is $r-4$. For any desired positive shortfall $d$, take $r=d+4$. The resulting order is $30d+133$. We make no minimality claim.

**Consequence.** Adding any fixed finite correction depending only on the number of leaves and the maximum degree cannot repair 392f. Every open graph here would receive the same correction at $(1,3)$.

## Proof of the counts

### Five per block

Even if we waive the port's own requirement, at least five vertices in the block must be selected. Only the port has an outside neighbor. In the following argument the two pairs of twins are $\{L,M\}$ and $\{R,T\}$.

* If both $a,b$ are selected, at least two twins are needed. With at most one selected twin, an unselected twin opposite an empty pair would have only one selected neighbor. Also at least one of $x,h,y$ is needed.
* If only $a$ is selected among $a,b$, then $y$ is forced, and $b$ needs a selected vertex in $\{L,M\}$. If only one of that pair is chosen, the other requires both $R,T$. If both are chosen, at least one of $x,h$ is still necessary. Interchanging the sides covers the opposite case.
* If neither $a$ nor $b$ is selected, both $x,y$ are forced. Each pair must supply at least one vertex to satisfy $a,b$. One selected vertex in each pair leaves both unselected twins short, so at least three twins are needed.

The five vertices $a,b,h,L,M$ work even with the port requirement restored.

### The rest costs exactly $r+2$

At least one of $s_1,z_1$ and one of $z_2,z_3$ must be selected. Otherwise $z_1$ or $z_2$, respectively, has at most one selected neighbor. The remaining $3r$ sites split into disjoint triples $(s_2,s_3,s_4),\ldots,(s_{3r-1},s_{3r},s_{3r+1})$. A triple with no selection leaves its middle vertex with only the port available. This proves the lower bound in both graphs.

For equality take $z_1,z_3$ and the middle site of each triple, together with the five specified vertices of every block. The two neighbors of $z_2$ are selected. Site $s_1$ sees $z_1$ and its port. Every unselected site in a triple sees its middle vertex and its port. This **one set** works on both sides of the deletion.

### The two matching numbers

Match each $s_i$ to its port, take $ax,by,LR,MT$ in each block, and take $z_1z_2$. This leaves just $z_3$ unmatched, reaching the order bound $\lfloor(10m+3)/2\rfloor$.

In both graphs the degree-two vertices $x,y$ put $a,b,h$ of every copy in $B$. These three vertices are mutually nonadjacent. The remaining contributions follow directly from the path.

* **Closed.** The other degree-two vertices are $z_1,z_2,z_3$. The only nontrivial component of $G[B]$ is the seven-vertex path in order $h_1,s_1,z_1,z_2,z_3,s_m,h_m$.
* **Open.** The other degree-two vertices are $z_1,z_2,s_m$. The only nontrivial components of $G[B]$ are the five-vertex path $h_1,s_1,z_1,z_2,z_3$ and the single edge $s_{m-1}h_{m-1}$.

The two matching sizes are therefore $3$ and $2+1=3$. Here we take ordinary matchings of the indicated induced subgraphs.

### Counting the switch

In the closed graph $N(A)=B$. The four twins per block each see one vertex of $B$. Exactly two ports, $h_1,h_m$, also qualify. Among sites, all but $s_1,s_2,s_{m-1},s_m$ qualify. Those four sites each see their port and at least one additional member of $B$. Each spacer $z_j$ sees two members, $x,y$ each see two, and $a,b$ see none. The sum is $4m+2+(m-4)=5m-2$.

In the open graph $N(A)=\{z_2\}$. Its neighbors $z_1,z_3$ are exactly $X$. This completes the proof.

## How many vertices change status?

In the 163-vertex example, **all 78 members of $X$ drop out and two different vertices enter**. The bound falls by 76, yet 80 vertices switch membership. Of those 80, exactly 79 keep their entire neighbor set.

For every $r\ge1$, no spacer belongs to the closed $X$, and the last site does not qualify either. The open $X$ consists of $z_1,z_3$. Thus the two sets are disjoint, and their symmetric difference has size $(5m-2)+2=5m$. Only $z_3$ among those changing status is incident to the cut edge. The other $5m-1$ vertices change status solely because of the change in the global test. [Lean proof](OneEdge/Flips.lean).
