# Writing any finite membership diagram into one inclusion order

[The puzzle](README.md) · [Interactive square](https://grativy6.github.io/peer-review/universal-set/explore.html) · [Proof interfaces](reviewer-note.md) · [Reproduction](VERIFY.md)

## Claim and quantifiers

Let $(M,E)$ be a nonempty model of Quine’s NF with full extensionality. Write

$$
x\subseteq_E y \quad\Longleftrightarrow\quad \forall z\in M\;(zEx\Longrightarrow zEy).
$$

Fix an arbitrary finite tuple $p$ of parameters in $M$ and a natural number $k$. There are distinct $t_i$ for $0\le i<k$ outside the tuple, chosen **before** the graph, such that for every binary matrix $G$ of size $k$ there is a membership relation $S$ on $M$ with

1. $(M,S)$ is an NF model isomorphic to $(M,E)$ by a map fixing $p$ pointwise.
2. $\subseteq_S$ and $\subseteq_E$ are equal on the entire carrier.
3. $S(p_i,p_j)\leftrightarrow E(p_i,p_j)$ for all protected pairs.
4. $S(t_i,t_j)\leftrightarrow G_{ij}=1$ for every ordered pair, including $i=j$.

The isomorphism need not fix $t$. If it did, the matrix could never change. All choices and finite lists in the argument are external to the model. Each instance uses only finitely many sets and operations.

## One switch first

The idea of lifting a permutation of elements to an inclusion automorphism comes from [Hamkins and Kikuchi, Theorem 2](https://arxiv.org/pdf/1601.06593v2#page=5). In NF we have to justify the images we use. We cannot appeal to unrestricted Replacement. We use only swaps of two elements, followed by finite composition.

Let $\sigma$ swap $a,b$. Define $F(y)$ by

$$
z\,E\, F(y) \quad\Longleftrightarrow\quad \sigma(z)\,E\,y.
$$

There is a legal NF formula here. If $z=a$, ask whether $bEy$. If $z=b$, ask whether $aEy$. Otherwise ask whether $zEy$. Give $a,b,z$ type zero and $y$ type one. Comprehension gives the image, and extensionality makes this operation an involution. It preserves and reflects inclusion. A protected set stays fixed whenever it contains both swapped elements or neither.

Put $xSy$ iff $F(x)E F(y)$. Then $F$ is an isomorphism from $(M,S)$ to $(M,E)$. To test $x\subseteq_S y$, change the quantified variable by the bijection $F$. The result is $F(x)\subseteq_E F(y)$, equivalent to $x\subseteq_E y$. See [Swaps.lean](Swaps.lean).

## Enough markers, even after protection

Start with the empty set and repeatedly take singletons. All positions are distinct. Otherwise injectivity of singleton would cancel down to equality between the empty set and a singleton. No object on the chain contains itself. The universal set $V$ is self-containing and never occurs as a member of a chain object.

Keep every second position. No retained object contains any other retained object. Color each retained object by the finite string recording which $p_i$ contain it. Some color occurs infinitely often. From that color take $2k^2$ distinct markers, one pair $a_{ij}, b_{ij}$ for every cell. A swap within any pair fixes every $p_i$ after lifting. This is external pigeonhole reasoning. No infinite, internally coded sequence of singletons is needed. See [Reservoir.lean](Reservoir.lean).

## A row stores, a column reads

Use gold for $a$ and blue for $b$. Simultaneously specify the probes by

$$
zEt_i \quad\Longleftrightarrow\quad
\big(\exists r<k\;\; a_{ri}Ez\big)
\quad\lor\quad
\big(\exists s<k\;\;z=b_{is}\big).
$$

Indices here range from zero. The displayed finite disjunctions are shorthand. For each term the gold parameter has type zero, $z$ and the blue parameter type one. [Matrix.lean](Matrix.lean) builds the same set as a finite union of individual cones with one extra point.

Among the markers, $t_i$ contains exactly the **blue markers in row $i$**. As soon as $k>0$, $VEt_i$ because $V$ contains every gold marker. This separates each probe from every marker.

For a requested $G$, swap $a_{ij}$ with $b_{ij}$ just where $G_{ij}=1$. These swaps are disjoint. Lift and compose them to form $F$. Each $F(t_i)$ still contains $V$ and therefore cannot itself be a marker. We obtain

$$
\begin{aligned}
t_i S t_j
&\iff F(t_i)\ E\ F(t_j)\\
&\iff F(t_i)\ E\ t_j\\
&\iff \text{some gold marker in column }j\text{ belongs to } F(t_i)\\
&\iff G_{ij}=1.
\end{aligned}
$$

The second line uses that $F(t_i)$ is outside the swapped markers. The third uses that it is not a blue marker. The last line uses the unique intersection of row $i$ and column $j$. The proof for $k=0$ has no matrix entries to check.

The diagonal diagram separates distinct probes. The all-zero and all-one diagrams show that no probe could have been protected. In the identity diagram, $t_i S t_i$ and $\neg(t_i S t_j)$ for $i\ne j$, so $t_i$ cannot be a subset of $t_j$. Because inclusion never changes, the visible square is always the identity. [Window.lean](Window.lean) · [Price.lean](Price.lean)

## What can a reader recover?

For a fixed $p$ and $t$, the reader may inspect every inclusion fact and the entire membership diagram on $p$. Let it also receive a fixed-length tag computed from the *whole* new membership relation. If it always returns the correct $k$ by $k$ matrix, two distinct matrices must have different tags. Thus $2^b\ge2^{k^2}$ for $b$ bits. Recording the matrix itself attains equality. The Lean statement [Hidden.sharp](Price.lean) quantifies over the tags and decoders. It does not require that the reader be efficient.

The single-loop case also proves a logical limitation. A formula in the inclusion language with the protected parameters would be invariant under every order automorphism fixing them. Our lifted swap changes the truth of self-membership at a probe, so such a formula cannot define self-membership globally. [Hidden.no_formula](Window.lean) allows **any** first-order candidate, without a stratification restriction on the attempted definition.

If an external reader receives the singleton assignment $s(x)=\{x\}$, then $xEy$ iff $s(x)\subseteq_E y$. This is the repair in [Hamkins and Kikuchi, Theorem 13](https://arxiv.org/pdf/1601.06593v2#page=16) and [Hidden.singleton_reader](Window.lean). A finite number of named singleton pairs can be protected by including both endpoints in $p$. That still leaves a fresh square elsewhere.

## Limits

* The order is literally identical on all labels. The full membership structures are isomorphic. There is no claim of different first-order theories or nonisomorphic models.
* Protected information means membership **between** finitely many designated objects. This need not preserve every incident edge touching one of those objects.
* The probes may depend on $k$ and the protected tuple. The stronger diagonal-only lemma in [Diagonal.lean](Diagonal.lean) fixes a single infinite list and realizes every finite initial loop pattern. Neither assertion prescribes an arbitrary infinite diagram in one step.
* The proof uses stratified comprehension with parameters in NF. The expression $xEx$ is a permitted query, even though using its negation to ask for a Russell set fails the typing discipline. Ordinary ZF has a different Foundation axiom. The argument does not transfer unchanged.
