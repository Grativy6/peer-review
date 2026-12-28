# Checking the end of Lemma 2.17

[Overview](README.md) · [Preprint, pp. 10–13](https://arxiv.org/pdf/2612.36019v1#page=10) · [Lean replay](VERIFY.md) · [Source record](sources.md)

**Verdict — incomplete, with a missing pointwise-image step in Claim 2.17.3.** The next displayed test for recovering the filter also needs a containment hypothesis. In Claim 2.17.4, the stated equivalence depends on the convention for ranks of names. Proposed replacements are marked separately.

## Target and inputs

The target is the final deduction on [p. 13](https://arxiv.org/pdf/2612.36019v1#page=13) of

$$
(\overline{\mathcal X}[G])_\eta=(V[H])_\eta,\qquad
\alpha=\lambda^{++},\qquad \eta=\pi(\alpha).
$$

Parenthesized subscripts select objects in the indicated extension whose ordinary cumulative rank is below the cutoff. The cutoff on both sides is the **collapsed ordinal**. No recomputation of successor cardinals in the outer universe is intended.

Here is a notation key for [pp. 4–10](https://arxiv.org/pdf/2612.36019v1#page=4).

| Short name | Poveda’s object |
|---|---|
| $U$ | The ground rank segment $V_{\alpha+\omega}^V$ |
| $R$ | $\mathcal X^*=\bigcup K$, union in the larger end-extension poset $\mathbb X^*$ |
| $X$ | $\mathcal X=R\cap V_\Theta^V$ |
| $S$ | $\mathcal X_*=\bigcup H=X\cap U$, union in the projected poset $\mathbb X_*$ |
| $M,N$ | The transitive collapse $\overline{\mathcal X}$ and $M[G]$ |
| $\pi,\sigma$ | The collapse $X\to M$ and its inverse |
| $\bar S$ | The pointwise image $\pi[S]$, a transitive element of $M$ |

Assume the setup of §2. The supercompact $\delta$ is regular and strongly inaccessible in the ground, $\lambda>\delta$, and $\Theta$ is sufficiently large and regular. Both ground posets use elementary submodels of the respective well-ordered algebras. Conditions have size below $\delta$ in the full-tower case and are countable in the countable-tower case.

We take as inputs the projection and elementary-union setup of 2.3–2.6, the dense covering sets of 2.12, the collapse computation in 2.14 and the description of $G$ in 2.15. The forward repair also uses Claim 2.17.1, specifically $V_\Theta^V\subseteq N$ and the restriction of $\sigma$ to a transitive member of $M$ belonging to $N$. We have not audited the construction of the generic ultrapower or the factor-map proof. We read the citation to 2.17 in 2.17.3 as referring to the earlier part of that lemma.

## Value and image

Since $U\in X$, Lemma 2.14 gives $\pi(U)=\pi[X\cap U]=\bar S$. Therefore

$$
\sigma(\bar S)=U,\qquad \sigma[\bar S]=X\cap U=S.
$$

Only the second expression applies the function separately to the members. The omission argument below with $D=\delta$ shows $S\ne U$.

**Proposed replacement.** Apply 2.17.1 to $\bar S$. Take the range of $\sigma\upharpoonright\bar S$ inside $N$. This gives $S\in N$ provided $N$ has the elementary set operations for taking ranges. [Recovery.lean](Recovery.lean) checks the pointwise-image identity.

## Why the shorter test can fail

For a condition $Y$, write $\xi_Y=\sup(Y\cap\delta)$ and $B_Y=V_{\xi_Y}^V$. The printed test checks $Y\cap B_Y=S\cap B_Y$. Definition 2.4 also requires containment for end extension. A difference in the definitions alone would leave open whether containment followed automatically in the particular generic union.

Here is an argument that it does not follow, conditional on the earlier setup. It uses **both** end-extension posets. All cardinal comparisons in steps 1 and 2 are ground-model comparisons.

### 1. A permanent omission

For every ground unbounded $D\subseteq\delta$, the following set is dense in the large forcing:

$$
E_D=\{Z\in\mathbb X^* \mid \exists d\in D\ (d<\xi_Z\ \wedge\ d\notin Z)\}.
$$

Fix $Z_0$. Put $\nu=|Z_0|$ in the ground. Choose $\beta<\delta$ with $|D\cap\beta|>\nu$ using regularity and $\nu^+<\delta$. By [2.12](https://arxiv.org/pdf/2612.36019v1#page=7) extend to $Z_1$ containing a set $u$ of size below $\delta$ with $\beta\in u$. The ordinal $b=\sup(u\cap\delta)$ belongs to $Z_1$ by elementarity and satisfies $\beta\le b<\delta$.

Take the Skolem hull $Z$ of $Z_0\cup\{b\}$ in the large algebra, including every member of $Z_0$ among the generators. It has size $\nu$ since the language is countable and $\nu$ is infinite. The inclusions $Z_0\subseteq Z\subseteq Z_1$ give the required end extension of $Z_0$. Since $\xi_Z\ge\beta$, some $d\in D\cap\beta$ is missing below its cutoff. This works for either size of condition.

The generic $K$ meets $E_D$. If that omitted $d$ ever belonged to another member of $K$, a common stronger condition would add it below the frozen cutoff. This is impossible. Thus **no ground unbounded subset of $\delta$ lies wholly in $R$**.

### 2. A large family at a cutoff actually reached

In $V$ group small conditions by $t(Y)=(\xi_Y,Y\cap B_Y)$. There are at most $\delta$ such pairs since $|\mathcal P(V_\xi)|<\delta$ for each $\xi<\delta$. Put

$$
F_t=\{a\subseteq\delta\mid\exists Y\in\mathbb X_*\ (t(Y)=t\ \wedge\ a\in Y)\}.
$$

The union of all $F_t$ having size at most $\delta$ has size at most $\delta$. By Cantor, some $a\subseteq\delta$ lies outside that union. Every family containing it has size greater than $\delta$.

**Why can we take such an $a$ in $R$?** The larger algebra has the smaller algebra and $\delta$ as parameters in Notation 2.3. Fix the tower case. Elementarity of a candidate in the smaller, set-sized algebra is expressible using satisfaction for that set structure. The poset, families, satisfaction relation and functions witnessing the cardinal bounds have ranks below the sufficiently large $\Theta$. The larger algebra thus sees the same existence assertion. By $R\prec\mathcal A^*$ choose such an $a$ in $R$. Its rank puts it in $S$, so choose $Y\in H$ with $a\in Y$. Then $t=t(Y)$ and $F_t$ are ground objects since $Y$ is a ground condition. The inequality $|F_t|>\delta$ holds in $V$.

### 3. First differences

In $V$ take $D_t$ to be the least differences between distinct pairs in $F_t$, viewing each subset as a binary sequence on $\delta$. This set is unbounded. Otherwise restriction to a bounded initial segment would inject $F_t$ into a power set of size below $\delta$.

By directedness, $Y\cap B_Y=S\cap B_Y$. Every $Z$ with $t(Z)=t(Y)$ passes the printed test. If all these $Z$ were subsets of $S$, then every member of $F_t$ would belong to $S$. The least difference of two such subsets is definable from them, so $D_t\subseteq S\subseteq R$. This contradicts step 1. **Some passing $Z$ is not even a subset of $S$**, so it cannot belong to $H$.

[Differences.lean](Differences.lean) checks the abstract ground counting and first differences. [Obstruction.lean](Obstruction.lean) checks the omission and contradiction implications. Applying the two arguments across forcing extensions, including the elementarity step, is the written part of this review.

## Proposed recovery formula

$$
H=\{Y\in\mathbb X_*\mid Y\subseteq S\ \wedge\ Y\cap B_Y=S\cap B_Y\}.
$$

The forward direction uses directedness. Conversely take such a $Y$ and any $Z\in H$. The ground Skolem hull of $Y\cup Z$ in the smaller algebra lies in $S$, since $S$ is elementary in the well-ordered structure. Both generators are ground conditions. Their hull has the right size and end-extends both by agreement below their respective cutoffs. Thus $Y$ is compatible with every member of $H$.

The ground set of conditions either extending $Y$ or incompatible with $Y$ is dense. The filter must meet it. The incompatible alternative has just been excluded. Upward closure now gives $Y\in H$. [Recovery.lean](Recovery.lean) proves this implication with its hull and genericity hypotheses explicit.

For internal recovery the poset and the graph of the ground map $Y\mapsto B_Y$ have rank below $\Theta$. By 2.17.1 both are available in $N$. Use **these ground cutoffs** and the recovered $S$ in bounded separation to form $H$ there. Under the valuation and small-name conditions below this gives $(V[H])_\Theta\subseteq N$, hence the needed forward inclusion.

## The reverse inclusion

The line introducing the proof of 2.17.4 calls the inclusion equivalent to an inclusion written with the cutoffs *before* the two generic extensions. This requires a convention.

Under the ordinary raw-name reading, $V_\eta[H]$ means evaluations of ground forcing names that are members of $V_\eta^V$. Each small-poset condition $Y$ contains the ordinal $\alpha=\lambda^{++}$. Indeed it is definable from the named $\lambda$ in the smaller algebra. The ordinal and the functions needed to compute those two successors are available in $V_{\alpha+\omega}^V$. Thus

$$
\operatorname{rank}(Y)>\alpha\ge\eta.
$$

The last inequality follows since the collapse of an ordinal is the order type of a subset of it.

With ordinary names made of pairs $\langle s,Y\rangle$, a name of rank below $\eta$ cannot have any active pair. All such names evaluate to the empty set. Yet $(V[H])_\eta$ contains $\{\varnothing\}$. On the left a one-pair name using the low tower condition $\bar p\in G$ already gives this singleton. Its rank is below $\eta$ since $M$ sees the tower below that internal cardinal and the pair adds only finitely many rank steps. Thus the **raw low-name inclusion** is false with those conventions.

If the notation simply means rank segments after evaluation, this particular objection disappears. A hierarchy using depth of names, a recoded poset or a separately adjoined low top condition would require its own check. The [one-condition control](Control.lean) tests raw set rank.

### Proposed one-sided argument

1. Work in $V[H]$. It contains $S=\bigcup H$, its transitive collapse $\pi_*$ and the inverse. By 2.14, $\pi_*=\pi\upharpoonright S$. Therefore $M_\eta=\pi_*[S\cap V_\alpha^V]$ belongs to $V[H]$. The parameters $\mathbb P,\alpha\in S$ and their collapsed versions are available. Use 2.15 and 2.15.1 with $\pi_*^{-1}$ and $S$ to form $G$ by separation.
2. Use low names **only on the left**. A value in $M[G]$ of rank below $\eta$ has a name in $M_\eta$ under the small-forcing hypotheses below.
3. Evaluate this name with $G$ inside $V[H]$. Well-founded valuation agrees by transitivity. The value still has rank below $\eta$. This yields the intended inclusion directly.

### The bounded-name obligation

Let $W$ be a transitive ground structure, $Q$ its forcing and $J$ its generic. Suppose an internal uncountable cardinal $\gamma$ exceeds the rank of $Q$. Use the increasing name hierarchy $N_0=\varnothing$, $N_{\beta+1}=\mathcal P^W(N_\beta\times Q)$ and unions at limits. Require the internal levels, separation for the atomic forcing relation, and the membership truth lemma. The levels $N_{\beta+1}$ for $\beta<\gamma$ must have rank below $\gamma$. The rank estimate uses a fixed finite increment per successor and suprema at limits, bounded for example by $\operatorname{rank}(Q)+\omega\cdot(\beta+2)$. This ordinal has internal cardinality below $\gamma$.

Given a name $t$ whose value has rank $\beta$, form the name of all pairs $(s,q)$ with $s\in N_\beta$, $q\in Q$ and $q$ forcing $s\in t$. This name lies in $N_{\beta+1}$. Soundness gives one inclusion on values. Conversely, each member of the old value has smaller rank. By induction it has a representative in $N_\beta$. The atomic truth lemma puts an appropriate condition of $J$ on that representative. No simultaneous choice of one condition for all members is required.

[ShortNames.lean](ShortNames.lean) takes the structural inputs explicitly and proves that induction and the one-sided comparison. For the forward use take $V$, $\mathbb X_*$, $H$, $\Theta$. For the reverse use take $M$, $\overline{\mathbb P}$, $G$, $\eta$. The reverse application requires the relevant fragment internally. Full ZFC for $M$ cannot simply be inferred from its being a collapse. [Source and hypothesis notes](sources.md) record this boundary.

### Checking the scope of the proposed repair

There are two different issues of closure. In the ground universe the suggested name pools for the small tower and all their stages up to $\alpha$ have rank below $\Theta$. The rank bounds are ordinal calculations. Through elementarity and collapse the analogous assertion is a candidate source of the pools **internal** to $M$. It does not identify the internal power set with the power set in the larger universe. The recoding only asks for internal separation, using the atomic forcing relation there.

A different closure is needed when arguing inside $N$ that evaluation with the recovered $H$ yields a member of $N$. The reverse direction evaluates in $V[H]$, where $G$ has already been recovered. Neither step requires that $H$ be a generic filter for $N$ or that $G$ be generic for $V[H]$. A proof using the forcing theorem for a transitive model of full ZFC must explain how its needed instances carry over to the specific structures here.

## Obligation table

| Item | Assessment | Basis |
|---|---|---|
| Value versus image in 2.17.3 | Failed as printed | 2.14 gives value $U$ and pointwise image $S$. |
| Filter test without containment | Failed under the earlier setup | Ground counting, elementarity and omission argument above. |
| Recovery with containment | Passed under the indicated hypotheses | Directed filter, ground decision and hull. |
| 2.17.4 read as raw low names on the right | Failed on that convention | Every original small-poset condition has high rank. |
| Recoding on the left and evaluation on the right | Conditional | Internal name formation, atomic truth, separation and closure under valuation. |
| Previous tower and ultrapower proofs | Not addressed | Inputs to this focused audit. |
| Theorem 2.1, Tower Sealing and Ultimate-L | Out of scope | No verdict on the full proof. |

The next check for the proposed argument is to verify the precise rank-bounded fragment available in $M$ and $N$, especially atomic forcing, name formation and valuation closure. The earlier factor-map argument is a separate question.
