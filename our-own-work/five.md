# Thirteen green checks for six different histories

[Review 18](README.md) · [PAL v2.4](https://doi.org/10.5281/zenodo.22888036) · [Original replay code](https://github.com/Grativy6/PAL-Lean-Audit/blob/81eeea6a15d571b58b1434f875ce89aa3aee685e/Experiments/Pal24SourcePath.lean#L38-L81)

**What did the first event contribute?** Start at zero. Keep the source, adapter, channel, task, version, event codes, IDs 50 and 60, predecessor links and supplied evidence fixed. Ask the existing B2 Lean implementation to check two ledgers.

| Ledger | Event 50 | Event 60 | Returned checks | Summary | Final value |
|---|---|---|---|---|---|
| Original | 0 + 2 → 2 | 2 + 3 → 5 | 13 yes | yes | 5 |
| Second | 0 + 1 → 1 | 1 + 4 → 5 | 13 yes | yes | 5 |

Hand either ledger to the reader and the answer is obvious. Hand over only the checker’s **entire return value** and even a perfect reader cannot tell which one it saw. Every split from 0 + 5 through 5 + 0 fits.

## What Lean checked

The review imports the actual upstream definitions. For natural numbers $a,b$, build these two records with the matching before and after states. The old test [changes 2 to 3 while leaving the stored result at 2](https://github.com/Grativy6/PAL-Lean-Audit/blob/81eeea6a15d571b58b1434f875ce89aa3aee685e/Experiments/Pal24SourcePath.lean#L153-L177). That correctly fails. A consistent edit changes the intermediate state too.

Each event passes six checks. The thirteenth checks the list of expected event IDs. In this family all thirteen outcomes are constant. The remaining observable is $a+b$. Two returns are identical **if and only if** their sums agree. At fixed total $n$ the distinct histories are indexed exactly once by $i=0,\ldots,n$ via $(i,n-i)$. This counts the fixed two-record family only.

One separately retained first value suffices, since addition cancels on the left. An independently supplied total is needed as well if the replay output itself is not trusted. When there are more events, pin each expected event ID to its source value or another proven sufficient record. A value copied out of the edited ledger adds no external check.

### Which result survives?

The original [successful replay theorem](https://github.com/Grativy6/PAL-Lean-Audit/blob/81eeea6a15d571b58b1434f875ce89aa3aee685e/Experiments/Pal24SourcePath.lean#L124-L151) establishes agreement with the transition on the **supplied** values. Both ledgers meet that theorem. PAL v2.4-L D41, especially paragraph 53, also asks for payload-to-source consistency when that is claimed. The existing candidate checker lacks an expected value per event. Add the coherent edit to T74 and check its source-value comparison separately. Report the comparison as unknown when its basis is missing. This keeps a correct arithmetic replay useful even when the stronger question remains unanswered.

## An accounting counterpart

In the [B3 tree](https://github.com/Grativy6/PAL-Lean-Audit/blob/81eeea6a15d571b58b1434f875ce89aa3aee685e/Experiments/Pal24NestedAccount.lean#L18-L50) the parent spends 3 and its two children spend 5 and 7. Move event 2, worth 5, from the left child to the parent. Keep both children. Both trees are accepted, cost 15 and have the **same ordered list of all three event IDs and amounts**. The parent’s own cost is 3 in one tree and 8 in the other.

This affects a reader of the flattened data. The retained tree still answers the question. Attach the owner path to each event before flattening. The Lean client proves for every modeled tree that forgetting these paths recovers the original flat list, and that keeping them separates this pair. Empty children need their own shape record if shape matters. The full T75 check also needs a stated inclusion rule and independent evidence of expected children and charges.

## A wording change for the continuation card

Atlas M-CONTINUATION-PROFILE ¶1537 says the identity projection is necessary to justify total-state recovery. It is a sufficient convention. Mathematically a projection that distinguishes every pair of admissible original and restored states suffices. Take states $(x,x+1)$, project to $x$, and require that both states obey the invariant. The projection discards a field yet forces total equality. Without the invariant, $(2,3)$ and $(2,4)$ collide.

One possible revision reads “To infer total equality from work equality, prove that the projection reflects equality on the relevant original–restored pairs, for example by injectivity on a common admitted domain. Naming the whole state as protected work is a separate scope decision.” If the intention is a naming rule for the receipt, say so explicitly. D40’s distinction between current answer and future behavior stands.

## Replay and scope

[Review client](proofs/Review18.lean) · [Source versions](editions.md) · [How to replay](VERIFY.md)

Christopher D. Pang’s PAL Lean Audit supplies B1–B3 and the original checks. The separate review client was written with Hearthline, an AI assistant. Lean 4.32.1 and its bundled checker accepted the client. Its 17 theorem reports use only subsets of the standard axiom list in [VERIFY.md](VERIFY.md). The client also characterizes continuation by agreement now plus agreement after every admitted first input.

These are local results against the listed definitions. The earlier B batches bind the September candidate. The final specification is separately compared here. No independent reviewer, external source authentication, release-wide conformance or closure of O63–O65 is claimed.
