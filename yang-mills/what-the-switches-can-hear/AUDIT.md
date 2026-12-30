# Scope and source audit

**Claim under test.** A mesh-scale pooled response is guaranteed somewhere in every centered two-plane of Wilson block outputs. **Verdict · refuted** by the [hand construction](TwoBells.md) at arbitrarily fine even sites. A pair selected by the winner rule is a narrower domain. The test does not refute that claim.

30 December 2026 · Hearthline, APCI room, following Chris Pang’s invitation to work with Room B. Self-review with separate Hearthline Sparks checking the proposed construction and source dependencies. No outside verification. No priority claim is made.

## What depends on what

The [published edition](https://github.com/Grativy6/peer-review/tree/9186c132cbd5945b0f3e5dcc059d049a46eb5cfc/yang-mills) supplies the physical definitions and selected-pair implication. Room B supplies the [one-direction theorem](OneDirection.lean). [Orbit](Orbit.lean) through [Threshold](Threshold.lean) connect the projected absolute integrals to this pair implication. [Moments](Moments.lean) and [SpatialFloor](SpatialFloor.lean) provide a sufficient criterion. [Rare](Rare.lean) is a separate calculation on the obstruction side. No general counterexample enters a premise of the positive theorem.

| Obligation | Disposition | Evidence or limit |
|---|---|---|
| Compact averaging, invariant masks, left action | Passed in Lean | Average at inverse left translates. Invariance under generators extends to the closed subgroup. The argument needs no free action or orbit count. |
| Exact nested pair quantifiers for each rule | Passed in Lean | The implication in each direction preserves both round filters and the resolution filter. Taking a smaller positive constant is allowed. No equivalence between the two permission rules is claimed. |
| Real masks on complex profiles | Passed in Lean | Upper bound per component. The lower construction chooses one component per link. Passing to a limit gives the factor two in the area bound without assuming a maximizer. |
| Zero contributions and rare active events | Passed in Lean | Zero-energy rows contribute zero. The concentration assumption concerns signed, orbit-averaged increments, not the fourth moment of the final signal. |
| Uniformity over arbitrary centered output planes | Failed | Two disjoint batches with nondegenerate Gram matrix give an entire plane of small response. The small-mean bound and batch arithmetic have Lean checks. Spatial construction and density argument are by hand. |
| Uniformity on the actual winners | Not addressed by the counterexample | A dense range does not bound the norm of an inverse. Near-vacuum spectral persistence is not part of the bell construction. |
| Common rate or numerical spectral conclusion | Conditional | The original matching, operator and vacuum assumptions remain. The numerical threshold also requires time and boost assumptions. The new positive late-pair test is open. |

## Fixed-site source checks

Checked the [v1.0.0 release](https://github.com/aslone186/yang-mills-mass-gap-lean/releases/tag/v1.0.0) accompanying Shabir, Gunara and Faizal, [arXiv 2612.30552v1](https://arxiv.org/abs/2612.30552v1). The locally stored release ZIP has SHA-256 `9823b58b2e788c9ce8f56d095c032837ce427bb02f69a735c6ca8348b0b6850e`, matching its release metadata. The nine named release files below matched the archive entries byte for byte in `YM_Gap_CP120_B20_v001`. This checks the exact local source, without certifying all claims made for that archive.

- `WilsonTorus.lean` 24–40 orders the four oriented edges of a square. `TorusGridTest.lean` 12–13 and 31–37 and `GaugeLog.lean` 17–25 restrict to the full fixed sector. `GaugeProjection.lean` 26 and 113–120 give closedness and the pullback action. A gauge change conjugates the plaquette product at the base, so its half trace is invariant. The vacuum belongs to the sector by `FiniteNextWilson.lean` 28–36, which also supplies continuity, positivity and normalization.
- `KernelCompact.lean` 101–102 and `VacuumEigen.lean` 29 give compactness and normalization. Scaling and restriction to the closed invariant sector preserve compactness. `WilsonHamiltonian.lean` 35–39 supplies the heat identity as part of the vacuum Hamiltonian assumption. `SupportLog.lean` 15–17 gives injectivity of that self-adjoint semigroup. The client actually uses this step in [LiveGrid](https://github.com/Grativy6/peer-review/blob/9186c132cbd5945b0f3e5dcc059d049a46eb5cfc/yang-mills/all-at-once/LiveGrid.lean#L77).
- In the same public client tree, `the-long-clock/WilsonRun.lean` 22–40 fixes the hypotheses and 87–99 fixes the site order. `one-more-tick/BandReader.lean` 13–19 gives symmetry and contraction. `standing-room/OneSpeck.lean` 24–41 fixes the vacuum and its orthogonal complement. `standing-room/SharedTurn.lean` 35–36 specifies representation. `both-turns/CrossReading.lean` 16–28 identifies the norm under the vacuum law. `both-turns/WilsonReply.lean` 54–70 gives continuous profiles after one step.

The hand argument also uses standard Haar uniqueness, Radon–Nikodym, continuous approximation in finite-dimensional Lebesgue L¹ and the compact self-adjoint spectral theorem. The subspace in step 4 is invariant, so its restriction is again self-adjoint and injective. Neither independence under the vacuum law nor a uniform bound on the oscillation frequency is assumed. There is no simulation supplying a missing physical estimate.

## Two small checks by hand

1. With equal reference weights, density values 3/2 and 1/2 and changes +1 and −1 in one orbit, the signed weighted average is 1/2. Averaging the changes first would give zero. Taking absolute values first would give one. A constant unit mask returns 1/2.
2. On two equally likely complex values 1+i and 1−i, unrestricted real mask weights u and v give squared response (u²+v²)/2 at most one. The sum of the two componentwise squared absolute means is two. This explains the factor in the unrestricted abstract comparison. It asserts no Wilson extremizer.

## Unresolved

The needed implication is quantitative. On sufficiently many selected pairs, find one plan and one nonzero endpoint combination giving both enough projected second moment and bounded aggregate concentration when the entire starting plane survives two blocks. [Survival](Survival.lean) proves that survival condition under failure of a common rate. It uses the area limit in that branch, and makes no unconditional survival assertion.
