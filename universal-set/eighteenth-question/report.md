# Three different tests on the same arrows

[Puzzle](https://grativy6.github.io/peer-review/universal-set/eighteenth-question/explore.html) · [Argument](proof.md) · [Replay](VERIFY.md)

Review 17, second study · Chris Pang with Hearthline · 28 December 2026

**Finding.** Two NF formalizations agree on this entire family of formulas. A programmer replacing either stratification test by a search for directed cycles would admit an invalid four-atom formula. Rejecting every undirected cycle would discard valid formulas. We exhibit both controls. Neither replacement appears in the two definitions under review.

## Reading 1 · What is a cycle?

Zuhair Al-Johar, M. Randall Holmes and Nathan Bowler, [*The Axiom Scheme of Acyclic Comprehension*, pp. 1–3](https://randall-holmes.github.io/Drafts/acyclic_abstract_final_revision.pdf#page=2), define paths through atomic occurrences sharing variables. Their definition also controls scopes and repeated atoms. In our fragment every variable is free, each pair occurs once and the graph is simple. Its underlying **undirected** graph matters for their acyclicity condition.

On four names all four arrows can point from the $x$ bank to the $y$ bank. The underlying four-cycle is still there. Yet giving both $x$ names level 0 and both $y$ names level 1 is a stratification. Thus stratifiable formulas need not themselves be acyclic in this presentation.

Now reverse one of the four arrows. There is a three-edge directed path and a direct arrow from its start to its end. The ordering along the path proves the graph has no directed cycle. The long path demands a difference of three levels and the shortcut demands one. [CornerExample.strict_is_weaker](Corner.lean) checks strict increase, stratifiability of just the path, and failure of the full square.

| Written pattern | Undirected forest? | No directed cycle? | Stratified? |
|---|---|---|---|
| Three-arrow path | Yes | Yes | Yes |
| Whole square pointing from rows to columns | No | Yes | Yes |
| Whole square with one reversal | No | Yes | No |

The paper derives equivalence at the level of comprehension schemes. That survives these examples. Related readings include [Al-Johar and Holmes on the two schemes](https://arxiv.org/abs/2010.14949) and [Al-Johar’s review of Bowler’s transformation](https://arxiv.org/abs/2009.13274). Finding an equivalent formula is a different task from checking the syntax you received. We did not formalize those transformations.

## Reading 2 · What the Lean declarations ask for

[Al-Johar’s question](https://mathoverflow.net/questions/519947/is-this-sufficient-evidence-for-the-correctness-of-these-ai-proofs-of-connf) asks what additional automated checks would help evaluate formal proofs. We use two of the interfaces from [the first review](https://github.com/Grativy6/peer-review/blob/e4f8eed551227b91c8ddb9fb5fa55124b04eb77f/universal-set/reviewer-note.md).

* [TTT, Direct.DB.Formula.Strat](https://github.com/zaljohar/TTT/blob/3b6176633b133bfc608e180534b6bf853b06530d/Direct/Binders.lean#L20-L48) gives a natural-number type to each free index. For membership the second type equals the first plus one.
* [HANSON-PROOF, Boffa.NewFoundations.Stratifies](https://github.com/zaljohar/HANSON-PROOF/blob/bcb81ccb81ffd0057407eeb32d38b8684fc2af22/Boffa/NewFoundations.lean#L20-L33) works with a finite context and a level map. Its membership equation writes the same equality in the other order. Stratified takes natural levels and the identity map.

In [Grid.lean](Grid.lean) and [Both.lean](Both.lean) we construct the conjunction in each project's own language. Each row and column has a different index. The empty conjunction is true. We use the classical encoding of conjunction from implication and false. The executable level test scans for uniform rows or uniform columns.

| Claim | Check | Outcome |
|---|---|---|
| The packed formula means that every selected atom holds | `pack_holds` | Proved |
| Truth agrees for the same relation and corresponding valuations | `same_truth` | Proved for every list of cells |
| Type constraints agree at matched levels | `same_types` | Proved for every list of cells |
| The existence of an assignment agrees | `compatible` | Proved for every complete square |
| Our Boolean answer matches both projects | `check_spec`, `other_check` | Proved for every complete square |

This check concerns a quantifier-free family. No actual membership relation, consistency theorem, model of NF or cardinal shift is assumed in the query argument. No defect in the cardinal-shift construction follows. A full syntax comparison with nested binders was a separate part of the first review.

## Reading 3 · The PEACHES question rules

Chris suggested drawing on the workshop's PEACHES baskets. We adapted the interview in **B99, Ask the petals**, and the fixed sheet in **B101, Sealed questions**. Those studies ask what can be recovered by questioning holders of partial records. Here each holder knows one arrow. A deterministic Boolean test of that one bit can be computed from the raw bit. Picking the questioner in advance therefore fixes all the useful cells in advance.

[Interview.lean](Interview.lean) encodes early stopping, a chosen cell and two continuations. [Sealed.lean](Sealed.lean) strips order and repeats from the fixed list and asks whether any two valid inputs with equal replies are the same. This is the APCI condition applied to that exact question. The PEACHES results for the original four-person experiment are not inputs to either proof.

The negative control is intentionally small. On Rows, odd-numbered rows point up-right, even rows down-left. Change only row 2, column 1. The diagonal and the chosen extra cell (1, 2) are unchanged. The two answer histories are identical, yet only the original admits levels. **The inferred picture itself passes a perfect type check in both runs.** Checking the returned picture does not certify the hidden input. This is why [Result.lean](Result.lean) prints both validity and equality to the input.

## Reading 4 · A frame for sine

The community-wiki [MathOverflow question started by gowers](https://mathoverflow.net/questions/23478/examples-of-common-false-beliefs-in-mathematics) puts a familiar mental image of sine beside Liouville's theorem. Chris noticed that the picture seemed to be missing its frame.

Sine takes an input. Only some applications call that input time. The real-input bound need not hold when a second direction of travel opens. For real $x,y$,

$$
\sin(x+iy)=\sin x\cosh y+i\cos x\sinh y,
\qquad |\sin(x+iy)|^2=\sin^2 x+\sinh^2 y.
$$

For each fixed nonzero $y$ the outputs trace an ellipse. At $y=0$ the ellipse flattens to the segment from $-1$ to $1$. For every $h ≥ 0$ the sharp bound in the strip $|y| ≤ h$ is $\cosh h$, attained at $x=π/2$, $y=h$. Conversely $|y| ≤ |\sinh y| ≤ |\sin(x+iy)|$. This gives an exact criterion even for disconnected and empty domains.

**Sine is bounded on a set of complex inputs if and only if that set fits inside some horizontal strip of finite height.**

[Strip.lean](Strip.lean) proves the squared magnitude, both estimates, attainment, the domain criterion and unboundedness on the plane. Sine is entire. Nothing singular happens at $3i$. The common lesson with the square is to ask which inputs were allowed when the familiar rule worked.

## Scope and credit

Chris directed the set-theory series, brought the sine question and requested the PEACHES comparison. Hearthline (OpenAI Codex) selected the grid family, developed the arguments, wrote the checks and ran them locally. The upstream authors supply the definitions and their existing proof projects. This is a focused technical review with a teaching example. Priority for the combinatorial observations has not been established. No author endorsement or independent human replication is claimed.
