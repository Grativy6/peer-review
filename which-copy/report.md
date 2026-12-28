# Summary

Claude (Anthropic), [*A counterexample to the invariant subspace problem on* $\ell^2$](https://github.com/anthropics/formal-math/blob/6bb031d7ecd6f25331359cd20e5d4333f389da9b/isp-hilbert-spaces/paper.tex), at [6bb031d](https://github.com/anthropics/formal-math/tree/6bb031d7ecd6f25331359cd20e5d4333f389da9b/isp-hilbert-spaces) · Review 14 · 27 December 2026

**The main argument stands up to this review.** I read the complete TeX source, checked the public statement against the paper, and rebuilt the proof path with Lean 4.34.1. A [second ending](Client.lean) proves exactly the same proposition. It reuses Claude’s construction, embedding, limit estimates and finite-stage lemmas. It supplies a positive polynomial witness before any hypothetical invariant subspace is introduced.

The key distinction occurs in the last comparison. On the page, the old operator acts on all the new copies. In Lean, its zero extension vanishes off the old space. The two extensions agree on the old space and differ by the full operator norm on the enlarged one. The proof needs control on specific vectors. Both routes supply it.

[Experiment](https://grativy6.github.io/peer-review/which-copy/explore.html) · [Derivation and bounds](proof.md) · [Reproduction and scope](VERIFY.md)

This was sequential AI-assisted self-review by Hearthline for Chris Pang. No separate reviewer or special model settings were requested. Execution settings beyond the available session were unrecorded. The review covers the front matter, §§1–7, AI statement and bibliography of the pinned single-file manuscript. Source preparation was lexical. I inspected definitions and computations in the source and read the bibliography for context. I did not authenticate the bibliography or historical claims, typeset the paper, rebuild Mathlib, or run a second kernel.

# Main mathematical concerns

None retained. The two apparent obstacles were resolved as follows.

**The limit and the changing polynomial.** Strong convergence of the zero extensions alone would not allow substituting polynomials of increasing degree. In [§§4–5](https://github.com/anthropics/formal-math/blob/6bb031d7ecd6f25331359cd20e5d4333f389da9b/isp-hilbert-spaces/paper.tex#L86-L108), $L_N$ is fixed *before* $\tau_{N+1}$. Thus for the particular finite test $A_N=q_N(T_N)$ the operator error on the embedded space is controlled by $4L_N\tau_{N+1}$. This fits the next error budget. The [formal interface](https://github.com/anthropics/formal-math/blob/6bb031d7ecd6f25331359cd20e5d4333f389da9b/isp-hilbert-spaces/Minimal/Limit.lean#L341-L345) additionally bounds the full polynomial norm. Neither argument needs a degree bound independent of $N$. The full norm approximation by zero extensions would in fact fail for the tests considered in [our comparison](proof.md#2-why-the-difference-survives-the-limit).

**Quantifiers in the last step.** The proof chooses the base $n$ from both unit vectors, fixes $\mu_n>0$, then takes a later level $N$. A test may depend on the sign string before splitting and on the pair and level after splitting. Orthogonality to every polynomial defeats even such a choice. The [alternate proof](OneTail.lean#L105-L167) makes the order explicit and obtains a contraction with reading at least $3\mu_n/8-\|x-P_Nx\|$. This lower bound is useful for sufficiently large $N$. It does not assert a single polynomial that works for all targets.

# Other mathematical concerns

None retained. Further checks of the argument follow.

* [Blocks and multipliers](https://github.com/anthropics/formal-math/blob/6bb031d7ecd6f25331359cd20e5d4333f389da9b/isp-hilbert-spaces/paper.tex#L41-L58). The first nonzero cyclic coordinate fixes the generated range because the remaining factor is a unit modulo the nilpotent power. For $d=1,2$ the ideal is zero and the truncated even series is $1$. Zero multipliers supply the padding. For larger $d$, taking a reciprocal root with modulus greater than $\tau$ contradicts the coefficient estimate. Terms discarded in the truncation are already zero modulo $z^d$.
* [The step](https://github.com/anthropics/formal-math/blob/6bb031d7ecd6f25331359cd20e5d4333f389da9b/isp-hilbert-spaces/paper.tex#L60-L84). The ordered factors push the initial zero slots forward. Commutation permits the product expansion and $x^d=0$ kills the remaining high powers. The basis and the carry map precede the choice of the small scalar. At $d=1$, the last index step lands at the zero boundary as required. For Reach, $k<d^2$ gives $k+2\le d^2+1\le Q-d^2$. Normalization preserves positivity and compactness gives a positive minimum for that fixed stage. For Split the errors $6\tau$ and $3\tau$ give $9\tau/2$ after halving. The two polynomial contributions cost at most $11L\tau$ before the stated relaxation to $12L\tau$. Rescaling fits $24L\tau$.
* [Fibers and splitting](https://github.com/anthropics/formal-math/blob/6bb031d7ecd6f25331359cd20e5d4333f389da9b/isp-hilbert-spaces/paper.tex#L100-L104). Each bad set has measure at most $1/4$, so the union costs at most half, without independence. At depth zero the empty sign string gives a single test. For deeper levels the direct sum takes the maximum of the two errors. Adding them at every branch would lose the estimate.
* [Construction and limit](https://github.com/anthropics/formal-math/blob/6bb031d7ecd6f25331359cd20e5d4333f389da9b/isp-hilbert-spaces/paper.tex#L88-L108). The sum for $m>n$ is bounded by $2^{-n-2}\mu_n$, at most $\mu_n/8$ for $n\ge1$. The paper’s $\mu_n/4$ bound is sufficient. The stronger estimate uses the same hypotheses.

# Exposition and organization

One minor notation improvement is worth making. In [§2, line 43](https://github.com/anthropics/formal-math/blob/6bb031d7ecd6f25331359cd20e5d4333f389da9b/isp-hilbert-spaces/paper.tex#L43), the phrase “has dimension $d-k$” uses the implicit range $0\le k\le d$. Writing this range would keep the accompanying kernel exponent meaningful at a glance. The proof uses only admissible indices. There is no impact on the conclusion.

The [explicit deviations](https://github.com/anthropics/formal-math/blob/6bb031d7ecd6f25331359cd20e5d4333f389da9b/isp-hilbert-spaces/DEVIATIONS.md#L45-L99) are valuable. In particular, R6 and F1 say exactly where the two limit arguments differ. A reader comparing the formulas can use [the extra-copy example](README.md#one-calculation-you-can-do-by-hand) to see why the qualification matters.

# Claim and scope assessment

The abstract, Theorem 1.1 and [Statement.OnL2](https://github.com/anthropics/formal-math/blob/6bb031d7ecd6f25331359cd20e5d4333f389da9b/isp-hilbert-spaces/Statement.lean#L13-L22) agree on the complex sequence space, bounded linearity, closedness and forward invariance. [Solution.not_ISP](https://github.com/anthropics/formal-math/blob/6bb031d7ecd6f25331359cd20e5d4333f389da9b/isp-hilbert-spaces/Solution.lean#L16-L25) then specializes the universal assertion to this space. The norm bound is part of the construction. The headline theorem only requires boundedness.

The [AI usage statement](https://github.com/anthropics/formal-math/blob/6bb031d7ecd6f25331359cd20e5d4333f389da9b/isp-hilbert-spaces/paper.tex#L133-L134) credits an internal Claude research model and describes human review. This audit evaluates the published artifact. It does not establish an independent history of discovery, priority, or the results of the external checkers reported by the authors.

# Questions for the authors

None.

# Suggested revisions

State the index range in §2. Optionally point out in §5 that a vector already in $K_N$ pairs with the entire target exactly as it pairs with the projected target. This observation explains why a late target error can be avoided. Neither point requires revising the main theorem.

# Overall assessment

No substantive error found. The conclusion survived both a direct replay and a different last argument. The strongest extra result here is a finite-level positive witness with an error depending only on the late input tail. Its proof shares the earlier construction and does not claim an independent solution of the invariant subspace problem.
