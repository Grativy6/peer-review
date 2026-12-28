# Scope of the self-review

[Review 18](README.md) · [Replay guide](VERIFY.md) · [Edition checks](editions.md)

Chris Pang selected the corpus and asked for an adversarial check of its claims and their history. Hearthline, an AI assistant, helped with the comparisons, proofs, code, documents and presentation. This is an author-side review. A reader can check the public mathematical arguments without access to any private conversations.

## Evidence by scope

| Evidence | What was checked | Where it stops |
|---|---|---|
| Publication identity | Public file inventories from 43 records cover 223 entries. The review compared 72 directly retrieved file targets and 151 additional entries by size and publisher checksum. | These counts include overlapping editions. They give no count of distinct proofs or human authors. [sources.json](sources.json) lists the selected 43 directly checked public files most relevant here. |
| PAL 2.4 | [Body and ledger comparison](atlas.md) and an exact check of [the public ZIP](https://zenodo.org/records/22888036). | No release-wide 2.4 verdict. The 2.3 and 2.4 targets have separate evidence requirements. |
| Review-specific proofs | The six [Lean clients](proofs) report 56 theorem dependencies. The bounded programs reproduce the recorded counterexamples and finite controls. | Lean checks the supplied definitions and premises. It cannot establish intended semantics or real-world deployment. |
| Earlier formal work | [PAL Lean Audit](https://github.com/Grativy6/PAL-Lean-Audit/tree/81eeea6a15d571b58b1434f875ce89aa3aee685e) supplied the pinned source for the imported models. The local review matched all 22 selected batches to their stored signatures and dependency lists, checked the historical root and repeated 16 companion target checks. | These populations overlap. The earlier batches retain their original target versions. One aggregate navigation check rejected a local untracked archive page linking outside the checkout. |
| Independent project scopes | The APCI 15-declaration core and four-theorem supplement, FRONT’s 163-declaration inventory, the 33 Context Parallax targets and the seven listed Single-Cut Transport 1.0 dependencies were checked under their respective pins. | The term “independent” here applies only to build scopes. Shared dependencies and repeated proofs cannot count as independent confirmation. |
| Other materials | [Related papers](branches.md), [transaction and account examples](interfaces.md), [replay failures](replay.md), [PECAN file comparison](pecan.md). | Selected theorem, software and documentary checks. No physical, biological or behavioral study was performed. |

## Test families

- **T01–T32.** Source, claim, layer placement, receipt grammar and selected documentation checks. The earlier test purposes were inspected. No new full human editorial or semantic review is certified.
- **T33–T48.** Account order versus causal priority, typed cost, retained history, case boundaries, completion and source limits. The scalar-floor argument uses the original operator fixture. The finite program checks dimensions 1–30.
- **T49–T72.** Boundary roles, arithmetic, reachable-image factorization, detector loss, transport, sorting and numerical examples. The [Atlas discussion](atlas.md) gives hypotheses, checks and countersamples.
- **T73–T75.** New review fixtures for continuation, source binding and nested accounting. There are 64 local cases. They intentionally test some claims stronger than the archived models. A complete official result would still require the appropriate source comparisons, evidence, review and authority.

## What remains open

We found no counterexample to the reachable-image factorization argument. That finding concerns the named theorem. The audit does not certify every other claim in the collection. In particular, an unresolved witness is distinct from a refutation. The first-occurrence question and three newer PAL obligations remain open. We make no independent priority, downstream-impact or universal conformance claim.
