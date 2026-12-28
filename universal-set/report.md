# Summary

**Review 17 · Seventeen sets** · Chris Pang with Hearthline · 28 December 2026

[Experiment](https://grativy6.github.io/peer-review/universal-set/explore.html) · [Information theorem](proof.md) · [Cross-project check](reviewer-note.md) · [Versions and replay](VERIFY.md)

We followed one question through a collection of set-theory papers and proof libraries. What survives when membership is represented by a different language, a restricted set of tests, or just the inclusion order?

**Verdict.** We found no contradiction in the selected proof endpoints. Two formalizations agree about the same binary relation once their domain conventions are aligned. Two other natural readings fail. An operation specified only on coded pairs need not have a unique output, and the complete inclusion order does not determine even the diagonal of membership in NF. We prove a stronger finite-diagram result separately.

This is a coordinated set of **17 targeted checks**. We read the indicated sections and rebuilt selected Lean import closures. We did not referee every line of every manuscript. The work was sequential AI-assisted self-review, without a second reviewer or a fresh independent kernel. Source identification, revision differences and limits appear in [VERIFY](VERIFY.md). Historical authorship, discovery and priority are outside the checks.

# Main mathematical concerns

No main-theorem defect was demonstrated in the selected claims. The important risk for a reader is silently changing the logical strength of the reported result.

### 1. Which formulas does NF admit?

The [standard formulation](https://plato.stanford.edu/entries/quine-nf/) and [Wilshaw’s exposition, §§2–3](https://zeramorphic.github.io/con-nf-paper/main.l.pdf#page=4) distinguish a sentence one can *ask* from a formula usable to form a set. A stratification assigns equal types at equality and raises the type by one across membership. A universal set follows from the predicate $x=x$. Its membership in itself follows by instantiation. The formula $x\in x$ cannot be stratified. The proposed Russell set leads to a contradiction by evaluating it on itself. [Controls.lean](Controls.lean) checks these distinctions on the imported syntax.

### 2. What does Holmes’ tangled-type reduction use?

In [Holmes, Theorem 1, pp. 5–6](https://randall-holmes.github.io/Papers/tangled.pdf#page=5), a finite batch of sentences in simple type theory induces a finite coloring of increasing choices of type levels. On an infinite homogeneous set, the windows starting at positions zero and one have the same color, giving the requested finite instances of type ambiguity. The size of the window depends on the finite batch. Compactness and the Specker implication are additional steps. We checked this finite-window reasoning in the text. We did not formalize the historical reductions.

### 3. What did Holmes and Wilshaw formalize?

Compare [*New Foundations is consistent*, v23](https://arxiv.org/pdf/1503.01406v23#page=1), [Wilshaw’s table of templates](https://zeramorphic.github.io/con-nf-paper/main.l.pdf#page=7) and the [actual Lean result file](https://github.com/leanprover-community/con-nf/blob/73f4033c7db83bce99c327606ad1ed9e947cd7f9/ConNF/Model/Result.lean). The project constructs the typed structure and the stated typed operations. Its [README](https://github.com/leanprover-community/con-nf/blob/73f4033c7db83bce99c327606ad1ed9e947cd7f9/README.md) distinguishes the mathematical implication to NF from the formalized construction. We rebuilt the 61 modules needed for the result file and checked its exposed facts. We did not count the written Hailperin and tangled-type reductions as additional kernel-checked theorems in this build.

### 4. Does the converse operation determine a unique set?

**No, if only its displayed pair tests are retained.** In [template P7](https://zeramorphic.github.io/con-nf-paper/main.l.pdf#page=7) and [converse'_spec](https://github.com/leanprover-community/con-nf/blob/73f4033c7db83bce99c327606ad1ed9e947cd7f9/ConNF/Model/Result.lean#L112-L118), only coded ordered pairs are tested. On empty input, both the empty output and the singleton of the empty object pass. Every Kuratowski pair has a member, so none is the empty object. [TypedCheck.lean](TypedCheck.lean) constructs both witnesses inside the actual typed hierarchy and instantiates the parameters with an inhabited probe sort. P7 asks for existence. Its intended assertion survives.

### 5. Is type assignment by variable spelling reliable?

Only if clashes have been handled. In the [named syntax](https://github.com/zaljohar/TTT/blob/3b6176633b133bfc608e180534b6bf853b06530d/Direct/Syntax.lean) a variable name receives one label. In the [de Bruijn syntax](https://github.com/zaljohar/TTT/blob/3b6176633b133bfc608e180534b6bf853b06530d/Direct/Binders.lean) each binder can choose locally. The two-quantifier example in [the reviewer note](reviewer-note.md) fails the naive same-name check. Renaming one bound variable preserves truth and restores a global assignment. This is a useful negative control when checking an NF parser.

### 6. Are the NF model predicates actually equivalent?

[Bridge.lean](Bridge.lean) and [Names.lean](Names.lean) give both implications on arbitrary nonempty carriers. They cover arbitrary finite parameter tuples and arbitrary comprehension slots. We compared the finite-context scheme in [the Boffa project](https://github.com/zaljohar/HANSON-PROOF/blob/bcb81ccb81ffd0057407eeb32d38b8684fc2af22/Boffa/NewFoundations.lean#L95-L125) with the de Bruijn and named Direct schemes. One direction uses the existing upstream named-to-de-Bruijn theorem. The two other conversions and their combination are review code.

### 7. Can a model claim pass on an empty carrier?

The Direct predicates alone can. No total valuation from the naturals into the empty type exists. The zero-parameter comprehension instance of the finite-context scheme instead forces an object. The exact equivalence requires nonemptiness on the Direct side. The public Direct proof supplies an infinite carrier and its [consistency lemma](https://github.com/zaljohar/TTT/blob/3b6176633b133bfc608e180534b6bf853b06530d/Direct/Calculus.lean#L186-L193) requires nonemptiness. The [upstream audit](https://github.com/zaljohar/TTT/blob/3b6176633b133bfc608e180534b6bf853b06530d/AUDIT.md) already discusses an empty-carrier control. We found no resulting failure of the headline claim.

### 8. Does the Boffa shift permit an illicit use of Separation?

In the [complete-branch corollary](https://github.com/zaljohar/HANSON-PROOF/blob/bcb81ccb81ffd0057407eeb32d38b8684fc2af22/paper/connf-detailed.tex#L1863-L2037) the automorphism transports a set and a coded bijection. A variable at level $n$ is interpreted after $n$ iterations. A membership target is transported one step further. The translated formula uses finitely many internal domain and graph parameters. This matters because Separation ranges over the [pure membership language](https://github.com/zaljohar/HANSON-PROOF/blob/bcb81ccb81ffd0057407eeb32d38b8684fc2af22/Boffa/MembershipLanguage.lean#L78-L103). The shift itself is external. We checked this distinction at the interface and rebuilt the closure of [NewFoundations.lean](https://github.com/zaljohar/HANSON-PROOF/blob/bcb81ccb81ffd0057407eeb32d38b8684fc2af22/Boffa/NewFoundations.lean). We did not independently reconstruct the forcing argument on paper.

### 9. Can the two projects exchange models?

Yes. The [direct model](https://github.com/zaljohar/TTT/blob/3b6176633b133bfc608e180534b6bf853b06530d/Direct.lean) on the naturals supplies satisfaction of the Boffa project’s NF sentences and hence its own consistency predicate. In reverse, **assuming the Boffa project’s ConZF**, its countable model supplies absence of a refutation in the Direct calculus. [Both clients](Bridge.lean#L168-L181) compile against the matched 4.19 sources. This is an exchange of evidence, not a claim that either project constructs the other’s intermediate objects.

### 10. Is the direct proof an internal ZFC derivation?

The joint theorem packages a tower, restrictions, a shift, two NF model presentations and absence of a derivation of falsity. [Al-Johar’s exact endpoint](https://github.com/zaljohar/TTT/blob/3b6176633b133bfc608e180534b6bf853b06530d/papers/TTT-Direct-Omega-Revised.tex#L468-L487) and [audit](https://github.com/zaljohar/TTT/blob/3b6176633b133bfc608e180534b6bf853b06530d/AUDIT.md) distinguish the Lean metatheory from an internal proof in a specified object theory. We rebuilt all 44 modules in the import closure of the frozen 4.19 proof, and compared the selected source files with the port.

### 11. Is a bijection onto an internal power set a Cantor contradiction?

In [the external-$F$ construction](https://github.com/zaljohar/ZF_F/blob/484bd6715ce976b3f4e800f135698351d5a187a4/ZFF/Theory.lean#L166-L185), the extra graph is external to the pure Separation scheme. The [checked endpoint](https://github.com/zaljohar/ZF_F/blob/484bd6715ce976b3f4e800f135698351d5a187a4/ZFF.lean) proves both satisfaction and the failure of a specific diagonal separation formula. The attempted diagonal predicate uses the extra graph. Its absence is essential. [ExternalCheck.lean](ExternalCheck.lean) probes that boundary. Adding the missing instance would change the theory.

### 12. Does that particular external-$F$ root formalize the entire NF corollary?

Its public root proves model existence and consistency for the specified theory with $F$. The [paper’s corollary](https://github.com/zaljohar/ZF_F/blob/484bd6715ce976b3f4e800f135698351d5a187a4/papers/ZFF-Direct.tex#L784-L807) uses a separate finite-basis theorem for stratified comprehension. We retained that dependency as a written obligation. We did not infer the corollary from a project name or silently import the later ZC proof.

### 13. What is the sentence in the ZC proof?

Here the assertion is of a different kind. [ZF.Code.NFConsistency](https://github.com/zaljohar/ZF_F/blob/04045a063ec7c720844f242391b6fed16a8c80db/ZC-Sandbox/ZF/BoundedNF.lean#L62-L73) is a closed pure coded sentence. The [root declaration](https://github.com/zaljohar/ZF_F/blob/04045a063ec7c720844f242391b6fed16a8c80db/ZC-Sandbox/ZF/Conclusion.lean#L23-L38) has type $\mathrm{Proves}(\mathrm{PureZC},\mathrm{NFConsistency})$. We inspected the [theory boundary](https://github.com/zaljohar/ZF_F/blob/04045a063ec7c720844f242391b6fed16a8c80db/ZC-Sandbox/ZF/TheoryPure.lean#L27-L43). The project’s convention includes Foundation and Choice. An internal derivation, a relative consistency implication and a model in the ambient metatheory are different assertions.

### 14. What ties the code back to derivations?

We rebuilt the six modules ending at [EncodingAudit.Endpoint](https://github.com/zaljohar/ZF_F/blob/04045a063ec7c720844f242391b6fed16a8c80db/ZC-NF-Encoding-Audit/Endpoint.lean#L39-L76) against that same ZC build. The results include the equivalence involving finite accepted proof witnesses under the stated freeness hypothesis and a transfer from named derivations. The relative result requires absence of a PureZC refutation. These are particularly valuable tests because numeral examples alone cannot settle an internally quantified assertion. We did not compare every conceivable coding.

# Other mathematical concerns

### 15. Can the inclusion order alone recover the diagonal?

[Hamkins and Kikuchi, Theorem 2 and Corollary 4](https://arxiv.org/pdf/1601.06593v2#page=5) use a permutation of elements, its action on sets and a pullback of membership. Their argument uses a minimal moved element in one step. In NF we avoid that premise, verify explicitly that the swaps have images by stratified comprehension, and build test objects for which the diagonal changes. [Window.lean](Window.lean) rules out even a first-order definition of the diagonal in the inclusion language with finitely many parameters. Their [Theorem 13](https://arxiv.org/pdf/1601.06593v2#page=16) supplies the natural repair by a singleton operator.

### 16. Do adjacent graph theorems already settle this comparison?

The hypotheses and the preserved information differ. [Hamkins and Kikuchi, Theorem 5 and Corollary 6](https://arxiv.org/pdf/1704.04480v1#page=8) obtain isomorphism of inclusion orders for certain countable models. NF has a universal top, so the unbounded ZFC inclusion order cannot be used as its order. [Adam-Day and Cameron, Theorem 4](https://arxiv.org/pdf/1708.07943v2#page=7) study finite connected loopy components in a double-edge graph under Anti-Foundation. Our test uses directed membership, literal equality of the inclusion relation on fixed labels, and finite protected tuples. These comparisons identify differences in the stated results. They establish no priority claim.

### 17. Exactly how much can be lost?

[Hidden.window](Window.lean) proves every directed diagram on a suitable finite tuple can occur with identical inclusion facts. [Hidden.sharp](Price.lean) proves the worst-case cost is exactly $k^2$ additional bits, even when the reader receives all inclusion facts and all membership facts between protected objects. [Hidden.seventeen](Price.lean) discharges existence on a countable carrier using the Direct model. The [worked proof](proof.md) gives the full construction and its limits. The [finite controls](check.py) test the local switch calculation rather than a purported finite model of NF.

# Exposition and organization

The most useful signpost is the type of the last theorem. A typed template, a model predicate, the absence of a derivation and an internal consistency sentence need distinct labels. On a theorem page we would put the carrier, available parameters and the role of the metatheory beside the declaration.

# Claim and scope assessment

The four clean tracks reached all selected endpoints. They required 679 upstream module builds across three Lean releases. The two $F$/ZC source selections share eleven byte-identical modules. The numbers describe workload, not independent votes. The checks do not certify the full branch histories, all external kernels, claims of priority or all supporting mathematical literature.

# Questions for the authors

Would it be useful to maintain a cross-project model-equivalence test and a common set of failing examples across release ports? The present comparison joins the two 4.19 inputs. A direct port of the comparison to both 4.36 trees remains a distinct check.

# Suggested revisions

Keep the nonempty-domain condition next to every standalone model comparison. State that P7 prescribes values only on pair inputs. Publish source, branch, theorem and target type together. Preserve explicit attribution to the upstream developments and their existing audits.

# Overall assessment

The strongest corroboration we can offer is constructive. The model exchange works on the selected inputs and the same model supports an additional theorem far beyond a single example. Our argument depends on the original existence proof. This report does not claim a new independent consistency proof of NF.
