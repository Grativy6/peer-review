# What gets through a handoff?

[Review 18](README.md) · [Bounded tests](checks/fixtures.py) · [Publications](editions.md) · [How to replay](VERIFY.md)

## Two open items go in. One comes out.

[P3LA v0.1](https://doi.org/10.5281/zenodo.21558616), §13.3 and the sample algorithm in §14, checks whether a nonempty residual becomes empty without a discharge receipt. The aspiration in ¶67 and ¶204 is to preserve the unresolved alternatives and their history.

Take unresolved IDs $\{1,2\}$, return $\{1\}$, and supply no discharge. The explicit emptiness check stays quiet. Item 2 vanished. The same can happen if the candidate first passes a check and a later narrowing step removes item 2.

**Exact boundary.** For pure deletion with no discharge, the stated emptiness clause guarantees that every previous ID survives for every allowed subset exactly when the input contains at most one ID. Pick a single surviving member to prove necessity. For sufficiency, a nonempty subset of a singleton is that singleton. With $n\ge1$ distinct inputs there are $2^n-2$ nonempty proper subsets that pass just this clause.

The [Lean client](proofs/Carry.lean) proves the boundary, the two-item and narrowing controls and the following repair. For stable IDs require $R_{\rm old}\subseteq R_{\rm new}\cup D$, where $D$ consists of the IDs with checked discharge evidence. Two such steps compose with the union of their validated discharge sets. A split or rename needs an explicit lineage and coverage map. Check the final emitted object after narrowing, or require the narrowing function to preserve this invariant.

This isolates one clause. A stronger implementation of `provenance_continuous` could already enforce the missing check. The paper’s illustrative gate gives no such postcondition. A reference to an accessible original record can preserve the item even when the display omits it. State whether IDs mean visible fields or all recoverable residuals.

In the same algorithm, prefer two independently defined predicates for authorization and occurrence. The statement `authorized(action) != occurred(action)` in ¶212 would reject the common case in which both are true if translated literally. Two independent reports can likewise agree and give equal counts in ¶209. The inference being prohibited is inferring one fact from the other without evidence. Test all four Boolean combinations, including authorized-and-occurred and neither. Type-change guards and comparisons over actual authority grants require their own definitions.

The [public P3LA schema](https://zenodo.org/records/21558616) confirms that the intended reading separates the two events. Its extension text bars treating agreement as independent evidence or authorization as occurrence. The residual object specifies arrays of unresolved items and discarded alternatives. A single-packet schema cannot by itself check coverage between two successive packets. This is an implementation clarification, with a narrower issue in the empty-list trigger.

## A change can restore the old content

[BRRRT v2.0](https://doi.org/10.5281/zenodo.22261831), §13.5 and the paired promotion tests at manuscript lines 751–753 require a stale expected base to fail and the state, journal and applicable debit to commit jointly. The expected active identity is an input. The paper also defines the candidate’s content identifier. An implementation has to decide what the active identity measures.

Suppose both histories begin at A. In one, nothing changes. In the other, a successful promotion installs B, then a later promotion restores A. If the active identifier is just a content label, the same comparison succeeds after both histories. If the intended question is “has a promotion intervened?”, the host needs an identity that changes on every accepted promotion, including restoration. This is the usual ABA issue. It does not require any two distinct contents to have the same digest. The v2.0 contract allowed a fresh generation. [BRRRT v2.0.1, §13.5, p. 18](https://doi.org/10.5281/zenodo.25728817) now requires one for every accepted promotion, including a reinstall. The experiment below tests that rule in a local model.

[Transaction experiment](checks/promotion.py) · [Replay and safety notes](VERIFY.md)

I built a small test host in a disposable directory with SQLite 3.45.1. The scope has a generation and a content value. Each successful commit advances the generation, writes a result row and consumes one supplied unit in a single transaction. All grants, names, events and gate inputs are synthetic fixtures. Time is a fixed model tick.

| Control | Observed result |
|---|---|
| A → B → A, and a separate reinstall of A | The older expected generation is rejected in both cases. |
| Two contenders with the same expected generation | Six races. One success, one stale-base record and one debit in each. |
| Two scopes competing for one remaining unit | Six races. One success, one spent-limit record and one debit in each. |
| Process exit after checking, pointer update, debit, or journal insert | Four child exits. On reopening, the old state, journal and fuel remained together in each case. |
| Process exit immediately after commit | New state, one success row and the debit survived together. Repeating the request consumed nothing more. |
| Twelve separate configuration and grant mutations | Each was rejected for its declared reason. Active state and fuel were unchanged. |

The two-writer checks use actual local processes and uncontrolled scheduling. Each run checks the outcome invariant. Five deliberate child exits occurred only in disposable test databases. This exercises process interruption with one local transaction engine. It establishes no power-loss guarantee, distributed coordination, protection of external side effects, or authentication of a real authorization. The reference implementation covers a subset of the proposal’s fields. In particular it has no external grant issuer or general policy language. It cannot confer operational conformance on BRRRT.

## Reading PPPS as a collection

| Source | What the current file actually binds | Checked boundary |
|---|---|---|
| [PEA Core 1.1.3](https://doi.org/10.5281/zenodo.21911684) | PAL 2.2, PECAN 1.0.4, optional SEED 0.3 and PPP 0.6 | All 36 earlier invariant texts survive from the retained 1.1.2 file. I37–39 separate missing consent, an independently justified protective crossing and routine assistance within an existing grant. Evidence of a test cannot itself authorize an action. |
| [PECAN 1.0.4](https://doi.org/10.5281/zenodo.21760884) | PAL 2.0 adapter and PEA 1.1.2 receiver | §15.4’s six PASS labels are expected specification cases. [The separate historical file mismatch](pecan.md) concerns the 22 draft checks. The absence of authority survives the other clean fields. A decision dependent on the current pass requires later causal re-entry. |
| [PPP Kernel 0.6](https://doi.org/10.5281/zenodo.21911684) | PAL 2.2, PEA 1.1.3, PECAN 1.0.4, SEED 0.3 | The 39 PEA invariant texts and eight judgment names agree exactly. The shared record does not merge roles. The apparent case collision at 18–21 is deliberate. `PEA-C18` and `PPP-C18` belong to different tables, with 21 and 20 entries. Never join on a bare integer. |
| [SEED 0.3](https://doi.org/10.5281/zenodo.21760893) | PAL 2.0, PECAN 1.0.4, PEA 1.1.2, PPP 0.5 | Counted 22 release cases. A simpler presentation cannot strengthen the claim or supply consent. Keep a path to the detailed record. |
| [A0 software 0.10.0](https://doi.org/10.5281/zenodo.21854554) | PAL 2.2 compatibility, with older named adapters where invoked | Thirty-two inherited ABK tests and eighteen additions are identifiable. Treat the preserved tests as evidence under their original versions. The text distinguishes architecture, implementation status, stale checks and crash/concurrency gaps. | | Source identities and measurement limits need their own check. |
| TIES 0.3 | Integrates the PAL 2.4 family and separately identified sources | Matched 28 of 29 declared file identities, including historical versions. One file, S03, remains unverified. |

A v2.4 edition placed alongside these older adapters creates no implicit migration. A defensible integration record should bind the actual emitting and receiving versions, list any field translation, preserve old data under its earlier contract, and test the new behavior on its own terms. One regression test should feed the new protective-action case through a receiver that predates its rule. The receiver must preserve unresolved meaning or route the case to an explicitly suitable adapter. The file history supports no retrospective claim that every receiver implements the later rule.

## Unresolved

The implementation exercises synthetic cases. The interpretation, enforcement and external grant history of an actual host would require separate evidence.
