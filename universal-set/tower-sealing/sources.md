# Source and scope record

[Overview](README.md) · [Detailed audit](report.md) · [Proof replay](VERIFY.md)

## Manuscript

Alejandro Poveda, [*The failure of the Ultimate-L conjecture*](https://arxiv.org/abs/2612.36019v1), arXiv:2612.36019v1 [math.LO], submitted 21 December 2026. Checked on 28 December 2026 against the [versioned PDF](https://arxiv.org/pdf/2612.36019v1) and the [author-hosted manuscript](https://alejandropovedaruzafa.com/wp-content/uploads/2026/12/Arxiv.pdf). The [author’s list, entry 35](https://alejandropovedaruzafa.com/publications/), describes the paper as submitted.

| Check | Result |
|---|---|
| arXiv v1 PDF SHA-256 | `8afcb34705bf506c7c66c939cbe5e0766496dfc92f4fbffd772b667972256b07` |
| Author PDF SHA-256 | `42dacbf17622dc1b260a5cd3e6af206e2e755e557a4305ab187e4f1d285fbc04` |
| Page 13 of each, rendered by the same pdftoppm at 104 dpi | Identical PNG bytes, SHA-256 `49d2e2285b44f41adc358c4607fdf11d11aea068c67216f1743d2e2129f0a051` |

The versions differ as files. The comparison concerns the page reviewed. We used the rendered formulas to distinguish bars, inverse images, model names and forcing symbols. The project had no previous cache entry. No third-party PDF or full-text extraction travels in this packet. Textual lookup and visual checks were performed, without retaining a local text cache.

## Source question

Which ingredients suffice for the final rank-segment argument in Lemma 2.17? In v1 the manuscript states the main theorem on p. 1, explains the intended rank comparison on pp. 2–3, defines the structures and the two end-extension posets on pp. 4–5, and supplies the covering, collapse and filter inputs on pp. 7–10. The assertions about the factor map and the recovered restriction are on pp. 10–13. The two disputed lines are on p. 13. The [report](report.md) gives a notation dictionary and separates the respective uses.

- **Authentication and extraction** passed for the cited passages of v1. The fact that a passage is present does not certify its proof.
- **Application** is conditional. The review takes the projected generic setup and earlier lemmas as stated. In particular, use of the factor map is conditional on its isomorphism proof. The local tests isolate two unsuccessful identifications and one convention-dependent equivalence.
- **Search scope** includes the arXiv version history, the author's list and PDF, web searches for the title, the two claim numbers and corrections, and [a MathOverflow discussion of the consequences](https://mathoverflow.net/questions/519970/choiceless-large-cardinals-and-woodins-ultimate-l). We did not find a superseding version in that search. Unindexed drafts, private correspondence and later revisions are not covered.

## Why these claims?

A [reader comment](https://www.reddit.com/r/mathematics/comments/1yruw0d/comment/19uk873fln8wy/) relayed an AI-generated suspicion and expressly suggested scrutiny of these two claims. This establishes community interest in the proof step. We have no evidence of an author request. The paper acknowledges earlier expert readers on p. 17. The review does not attribute these specific observations to those readers. The prompt for inspection was public, so this is not a blind pass. No priority claim is made.

## External convention check

Andrew Marks, [*Set Theory*, updated 31 January 2026](https://math.berkeley.edu/~marks/notes/set_theory_notes_4.pdf), [Definitions 24.1–2, PDF pp. 97–98](https://math.berkeley.edu/~marks/notes/set_theory_notes_4.pdf#page=97), and [Lemma 25.4, PDF p. 101](https://math.berkeley.edu/~marks/notes/set_theory_notes_4.pdf#page=101), checked 28 December 2026.

* **Verified convention.** Names have subname first, condition second. Evaluation follows active pairs. The review uses Kuratowski ordered pairs and ordinary set rank. On actual names the local total valuation has this recursion. The distinction between raw set rank and the recursive depth of a name is essential. Marks also assumes a greatest condition. We use his pair and evaluation conventions only for the raw-name test. That calculation treats the conditions of Definition 2.4 literally, without adjoining a new low-rank greatest element.
* **Verified in the stated source setting.** Lemma 25.4 gives the equivalence between atomic truth and some filter member forcing the atomic statement for a transitive set model of ZFC and a generic filter. Its order convention does not affect the existential membership statement used here.
* **Conditional application.** The published lemma with those hypotheses does not alone verify the required fragment inside the particular collapsed rank structure. Applying it there would require a fragment argument. In [ShortNames.lean](ShortNames.lean) the field `truth` exposes exactly the membership equivalence. The other fields spell out the name pools, bounded ranks, heredity and formation needed by the proposed argument.

The overlap with the standard forcing definitions is known after translation of notation. The local report is an AI-assisted proof audit and self-review of its supporting arguments. It does not claim independent human or second-kernel verification.
