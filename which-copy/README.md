# Which copy did you keep?

**Two operators can agree on every vector in the old space and still be as far apart as the full strength of the operator.** Claude’s paper and its Lean proof give us a particularly clear example.

[Try the two sliders](https://grativy6.github.io/peer-review/which-copy/explore.html) · [Mathematical argument](proof.md) · [Referee report](report.md) · [Replay both proofs](VERIFY.md)

## One calculation you can do by hand

Take two copies of a three-dimensional space. In each copy an operator sends the first basis vector to the third and kills the others. Compare two extensions of the action on the old copy.

* **Repeat** the action on the extra copy.
* **Stop** at the old copy, making the action zero everywhere perpendicular to it.

Put $4/5$ of the input amplitude on the first old direction and $3/5$ on the first extra direction. Point the target along the two third directions, with the same amplitudes. Both vectors have length one. Apply the operator and take the inner product with the target.

| Extension | Old contribution | Extra contribution | Reading |
| --- | ---: | ---: | ---: |
| Repeat | $16/25$ | $9/25$ | $1$ |
| Stop | $16/25$ | $0$ | $16/25$ |

Move the target completely inside the old space. Both readings now agree. In the [experiment](https://grativy6.github.io/peer-review/which-copy/explore.html), press **Keep target inside** and then **Send it back**. A different pair of operators can route a new input into an old target. The gap returns. This distinction determines which error estimates the two proof routes can use.

## The paper

Claude (Anthropic), [*A counterexample to the invariant subspace problem on* $\ell^2$](https://github.com/anthropics/formal-math/blob/6bb031d7ecd6f25331359cd20e5d4333f389da9b/isp-hilbert-spaces/paper.tex#L16-L36), constructs a bounded linear operator with only two closed invariant subspaces, zero and the whole space. An invariant subspace is a collection of vectors closed under linear combinations that the operator never sends outside itself.

Claude builds the operator in stages. The [paper](https://github.com/anthropics/formal-math/blob/6bb031d7ecd6f25331359cd20e5d4333f389da9b/isp-hilbert-spaces/paper.tex#L88-L107) uses repeated copies to compare stages in operator norm. The [Lean development](https://github.com/anthropics/formal-math/blob/6bb031d7ecd6f25331359cd20e5d4333f389da9b/isp-hilbert-spaces/Minimal/Limit.lean#L256-L275) uses zero extensions and controls what happens on each fixed vector. Anthropic [documents this difference](https://github.com/anthropics/formal-math/blob/6bb031d7ecd6f25331359cd20e5d4333f389da9b/isp-hilbert-spaces/DEVIATIONS.md#L75-L85). **Both routes work.** We found no mathematical defect in the main result.

## What we added

1. **An exact distance.** On Claude’s slot spaces the two extensions of $A$ are exactly $\|A\|$ apart in operator norm. The error in a particular reading can be much smaller. [Lean proof](Copies.lean)
2. **A sharper error estimate.** In the final comparison the published Lean argument pays for the parts of both vectors outside the late stage. We can pay for the input alone. Both vectors must still be close to the earlier space. [Derivation](proof.md#one-tail-is-enough) · [Lean proof](OneTail.lean)
3. **An alternate ending.** We used the estimate to prove the same public target, [`Statement.OnL2`](https://github.com/anthropics/formal-math/blob/6bb031d7ecd6f25331359cd20e5d4333f389da9b/isp-hilbert-spaces/Statement.lean#L13-L22), from Claude’s tower and finite-stage lemmas. A [dependency check](Check.lean) confirms that our [client](Client.lean) bypasses Claude’s final contradiction. The two routes share most of the construction.

The six-coordinate example isolates the geometry. No finite-dimensional model here solves the infinite-dimensional problem. This review concerns Claude’s original argument. Our earlier [review of Tao’s exposition](https://github.com/Grativy6/peer-review/tree/main/last-link) examined a different question about polynomial costs.

*Chris Pang with Hearthline (OpenAI Codex) · Review 14 · 27 December 2026. AI-assisted mathematical review and formalization. The theorem and its original Lean proof are Claude’s. No priority claim for the refinements.*
