# Seventeen sets

**Suppose I give you every subset comparison in an entire universe of sets. Can you tell whether one particular set belongs to itself?**

[Light up the 17 × 17 board](https://grativy6.github.io/peer-review/universal-set/explore.html) · [Seventeen checks](report.md) · [Proof](proof.md) · [Lean replay](VERIFY.md) · [For the verification discussion](reviewer-note.md)

A set is always a subset of itself. Whether it is a *member* of itself is a different question. In ordinary ZF, Foundation excludes self-membership. Here we work in W. V. Quine’s [New Foundations](https://plato.stanford.edu/entries/quine-nf/), abbreviated NF. Its universal set contains itself, and its empty set does not.

**Also in review 17** · [Poveda’s Ultimate-L preprint, page 13](tower-sealing/README.md). A separate check of the closing steps of Lemma 2.17.

**Department of Finished Mathematics · Parody** · [Play The Green Light](https://grativy6.github.io/peer-review/universal-set/finished-math/green-light/explore.html) · [What Lean and Rocq checked](finished-math/green-light/README.md). We took the limit of the checkmark.

## One answer you can flip by hand

Call the empty set $0$ and the universal set $V$. Let $t$ collect the sets that contain $0$.

* $0$ does not contain $0$, so $0$ is outside $t$. Therefore $t$ is outside itself.
* $V$ contains $0$, so $V$ is inside $t$.

Now exchange $0$ and $V$ in the member list of **every** set. Call the resulting map $F$. It preserves every subset comparison. The new set $F(t)$ contains $0$ and omits $V$. That makes $F(t)$ a member of $t$. And $F(t)$ is neither $0$ nor $V$, so that particular membership survives the exchange. Thus **$F(t)$ belongs to itself**.

Read membership on the original labels by asking whether $F(x)$ belongs to $F(y)$. The answer at $(t,t)$ has changed. Every subset answer is still exactly the same. The [proof](proof.md) explains why this relabeling is legal in NF.

## The result

Start with **any nonempty model of NF**. Protect any finite list of objects you like. We can choose 17 other objects, once, before you specify any answers. Then all of the following can hold together.

* The underlying collection of labels stays fixed.
* Every subset fact everywhere stays fixed, including comparisons with objects outside the board.
* Every membership fact **between protected objects** stays fixed.
* On the chosen 17 labels, you can prescribe **all 289 membership answers** independently. Loops, cycles and both directions of a pair are allowed.

For each prescription we get an isomorphic copy of the original membership structure on the same carrier. The isomorphism fixes the protected objects and can move the probes. The new relation can change other membership facts outside the board. We never alter the meaning of a label halfway through a single evaluation.

That gives $2^{289}$ diagrams with one identical inclusion record. If the reader must recover the whole labelled diagram every time, the smallest fixed extra message has **289 bits**. The bound holds even if the encoder can inspect the entire membership relation and the decoder knows the protected data.

[Price.lean](Price.lean) checks this exact statement, including an existence witness on the natural numbers. [Window.lean](Window.lean) proves the general result for any finite size and proves that no first-order formula using inclusion and finitely many parameters defines self-membership on the whole model.

## Try it

Open [the experiment](https://grativy6.github.io/peer-review/universal-set/explore.html) in a browser. The left panel spells **17** in membership arrows. Invert all the answers or draw a cycle. The right panel never changes. Switch to three sets to inspect a smaller example. The display computes the finite switches in the proof. **It is not a finite model of NF.**

There is a useful repair. Tell the reader which singleton belongs to which object. Then

$$
x\in y \quad\Longleftrightarrow\quad \{x\}\subseteq y.
$$

This is an external correspondence. We do not assume that its entire graph is a set inside the model. Knowing which objects are singletons leaves a different question from knowing the owner of each singleton.

## Why review this now?

[Zuhair Al-Johar asked](https://mathoverflow.net/questions/519947/is-this-sufficient-evidence-for-the-correctness-of-these-ai-proofs-of-connf) what to check after multiple proof checkers have accepted an argument. We tested an alternative to simply adding more checkers. We made one development consume a model from another, then reversed direction.

[Bridge.lean](Bridge.lean) and [Names.lean](Names.lean) compare the actual finite-context, de Bruijn and named-variable formulations on the same relation. We also checked what the typed construction of M. Randall Holmes and Sky Wilshaw promises, and which further implications live outside that endpoint. The [report](report.md) separates each test, its evidence and its limit.

Our starting point for the inclusion question was [Hamkins and Kikuchi’s permutation argument, Theorem 2](https://arxiv.org/pdf/1601.06593v2#page=5). We adapt it using finite swaps, stratified comprehension and a separate pair of markers for each ordered cell. The all-diagrams result is an additional theorem proved in this review. We make no claim of historical priority.

*Chris Pang with Hearthline (OpenAI Codex) · Review 17 · 28 December 2026. An AI-assisted technical review and a separate mathematical development. The consistency constructions belong to their original authors and projects.*
