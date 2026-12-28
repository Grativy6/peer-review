# A check I would add after kernel verification

[Review 17](README.md) · [Results by source](report.md) · [Replay](VERIFY.md)

[Zuhair Al-Johar’s verification question](https://mathoverflow.net/questions/519947/is-this-sufficient-evidence-for-the-correctness-of-these-ai-proofs-of-connf) asks what further checks can usefully follow successful proof checking. We tested **exchange of models between two formalizations**. The conclusion is about specific pinned sources. It is not a certification of every historical export, AI proof or manuscript.

## The proposed test

Suppose two libraries both say “model of NF”. Give them the same nonempty carrier $M$ and an arbitrary relation $R$ on it. Prove equivalence of their model predicates *before* choosing a favourite model. Then use each construction against the other library’s target.

This checks the location of bound variables, what happens to free parameters, whether an extra symbol was silently admitted and whether a change of coding changes the set of formulas. Rerunning the same statement on another kernel answers a different question.

### Three concrete interfaces

* [Boffa.NewFoundations.models](https://github.com/zaljohar/HANSON-PROOF/blob/bcb81ccb81ffd0057407eeb32d38b8684fc2af22/Boffa/NewFoundations.lean#L95-L125) uses a formula with $n+1$ available variables. Slot zero is distinguished. The other $n$ are parameters. Quantification uses a fresh bound position. The actual sentence theorem also has an assignment for constants.
* [Direct.DB.Model](https://github.com/zaljohar/TTT/blob/3b6176633b133bfc608e180534b6bf853b06530d/Direct/Binders.lean#L20-L55) represents variables by natural numbers and quantifiers by a shift of indices. Any index can be the comprehension variable. A binder makes its own type choice.
* [Direct.NF](https://github.com/zaljohar/TTT/blob/3b6176633b133bfc608e180534b6bf853b06530d/Direct/Syntax.lean) uses named variables. [The upstream translation](https://github.com/zaljohar/TTT/blob/3b6176633b133bfc608e180534b6bf853b06530d/Direct/Binders.lean#L114-L149) supplies the hard direction from its model predicate to the de Bruijn one. The same syntax and binder source bytes occur in the [older release used here](https://github.com/zaljohar/TTT/blob/3b6176633b133bfc608e180534b6bf853b06530d/frozen/TTT-Direct-Omega-Lean.zip).

Our [Bridge.lean](Bridge.lean) imports the original declarations from both projects. [Names.lean](Names.lean) completes the comparison. With $c$ an assignment $\mathbb N\to M$, the following conditions are equivalent.

1. The Boffa sentence theory holds under $c$.
2. The finite-context semantic scheme holds.
3. The Direct de Bruijn predicate holds.
4. The Direct named-variable predicate holds.

**Why the quantifier on $c$ matters.** An infinite list of assignments to an empty carrier cannot exist. Consequently the bare Direct predicates hold vacuously there. The finite-context semantic scheme includes a zero-parameter instance asking for the empty set and excludes that carrier. The exact unrestricted equivalence is

$$
\mathrm{Scheme}(R)\ \Longleftrightarrow\ (M\ne\varnothing\ \land\ \mathrm{DB.Model}(R)).
$$

See [the empty control](Bridge.lean#L176-L186). This is a diagnostic for an omitted guard. The Direct joint theorem uses $\mathbb N$ and its soundness-to-consistency step [requires a nonempty carrier](https://github.com/zaljohar/TTT/blob/3b6176633b133bfc608e180534b6bf853b06530d/Direct/Calculus.lean#L186-L193). The Boffa theorem supplies $c$. Al-Johar’s [existing audit](https://github.com/zaljohar/TTT/blob/3b6176633b133bfc608e180534b6bf853b06530d/AUDIT.md) already treats the related empty-carrier issue.

## The part a small test could miss

Read the two quantifiers below as separate scopes.

$$
(\exists z\ z\in x)\quad\Longrightarrow\quad(\exists z\ x\in z).
$$

One global type for the spelling $z$ cannot be both one lower and one higher than the type of $x$. Freshening the second occurrence to $w$ preserves truth under **every** relation. The locally scoped encoding accepts the original. [Controls.lean](Controls.lean) checks all three facts. Testing only variable names that are already globally fresh would miss this distinction.

The reverse compilation also has to handle a comprehension index much larger than any variable mentioned in the body. The proof in **pack** supplies a finite cutoff by structural induction, then works for any slot map respecting the environment below it. **slot** reserves position zero for the selected variable. An out-of-range fallback is harmless only because the induction has proved it cannot be observed. Universal and existential quantification are interchanged using classical negation. The other direction extends a finite assignment by padding and proves that adjoining a bound variable commutes with trimming.

## The two cross-checks

| Source of evidence | Target actually obtained |
| --- | --- |
| The model on naturals in Direct.end_to_end | The Boffa library’s own New Foundations consistency predicate, through its own model-soundness lemma |
| The countable NF model supplied by the Boffa shift route assuming its ConZF | Absence of an empty-context derivation of falsity in the Direct calculus |

The second result keeps its original assumption. The first proves no existence of a cardinal-shifting automorphism. The new work is the transfer on arbitrary relations and its use with both actual libraries. We did not establish equivalence of their entire proof calculi, compare all internal nonstandard codes or prove either construction from scratch.

For a future automated check, preserve the original project-specific audits and compile this client in a fresh output directory with the two sources pinned together. Keep the empty carrier, shadowed name, empty parameter list, universal set and forbidden Russell witness as distinct controls. Report which pair of model definitions passed.
