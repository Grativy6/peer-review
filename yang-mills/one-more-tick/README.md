# One More Tick · Review 21

**A probe that keeps seeing slow modes · Chris Pang with Hearthline · 29 December 2026 · AI-assisted mathematics and Lean formalization**

[Try the two machines](https://grativy6.github.io/peer-review/yang-mills/one-more-tick/explore.html) · [Proof of the improvement](BRIDGE.md) · [What to measure](MEASURE.md) · [Continuum comparison](CLOCK.md) · [Replay](VERIFY.md) · [Map](MAP.md)

[Download the standalone packet](https://github.com/Grativy6/peer-review/raw/refs/heads/main/yang-mills/one-more-tick.zip) · [Original review](https://github.com/Grativy6/peer-review/tree/main/yang-mills) · [Gallery](https://grativy6.github.io/peer-review/#one-more-tick)

## Question and credit

Chris asked what to measure when thin winding loops lose the very signal we want. The question comes from an earlier finite-volume SU(2) calculation and the workshop's studies of how information survives a change of representation. Here the main Lean client imports the actual compact-group Wilson construction from Shabir, Gunara and Faizal's [revision 146](https://github.com/aslone186/yang-mills-mass-gap-lean/releases/tag/v1.0.0). It changes the sufficient test for that construction.

## What a mass gap would mean

Subtract the vacuum. In Euclidean time a state of definite energy $E$ retains the fraction $e^{-aE}$ in one step of duration $a$. A physical gap at least $m>0$ means that **every** excitation has energy at least $m$. Small energy means slow decay. A mode whose energy goes to zero can look almost constant over a fixed physical time.

Two ways to get fooled are especially easy to confuse.

- A measured quantity can disappear quickly because it barely sees the slow motion.
- A measured quantity can remain almost unchanged for one tick because each tick is getting shorter. Even a fixed positive energy produces a one-tick return tending to one.

So first ask whether the instrument sees the slow states. Then ask how slowly any of those states can fade. Finally check that the physical units and the field being measured survive the limiting procedure.

## What to measure instead

Use **a family of gauge-invariant comparisons of whole spatial slices**. The paper already constructs a finite space from rows of a polynomial approximation to the transfer kernel. We use its exact space, refine the approximation budget, and show how to test it.

1. Include the vacuum and remove it from the decay test by orthogonality. Keep the entire projected row span at each scale.
2. Form its one-step matrix. For one probe, choose a unit combination with largest non-vacuum return. That choice seeks the slowest motion. Use the whole family when the question concerns every direction. A separate raw test can use a trial reference in place of knowing the vacuum in advance.
3. For a time comparison, retain the projected coordinates of the initial signal and **one extra number** measuring the squared norm left out. Subsequent readings use powers of the finite matrix.

The dimension can grow quickly. The construction is a finite characterization, with no claim that the largest examples can be enumerated on available hardware.

**One instrument, conditional on something to hear.** If there is a centered unit state whose one-step loss divided by the time step is at most $C$, the best retained probe carries asymptotically at least the fraction $1-C/E$ of its squared norm below a fixed energy ceiling $E>C$. This is a lower limit. [Signal](Signal.lean) states the assumptions and proves the eventual comparison. It is distinct from detecting every direction with the whole span.

## Three checked consequences

| Question | Result | Reading |
|---|---|---|
| Can an entire bounded energy band hide? | A unit vector of energy support in $[0,E]$ loses at most $(am/2)e^{aE}$ in norm. This tends to zero with $a$ at fixed $m,E$, with no volume factor. | [LowWindow](LowWindow.lean) · [BandLimit](BandLimit.lean) |
| What must the retained directions prove? | At $0<am\le1/2$, with discarded-column norm at most $am/2$, a retained transfer-form lower bound $m$ suffices for physical energy $m$. The cited release asks for $2m$ in its corresponding sufficient test. | [WilsonBridge](WilsonBridge.lean) · [TorusProbes](TorusProbes.lean) · [TrialProbe](TrialProbe.lean) |
| Can the finite matrix replace the full time evolution in the comparison? | On each bounded physical time interval the uniform error goes to zero. With the initial scalar included, convergence of the finite and full diagonal samples is equivalent. The resulting implication reaches the release's conditional continuum spectral conclusion. | [FiniteClock](FiniteClock.lean) · [MatrixSamples](MatrixSamples.lean) · [OrderedProbe](OrderedProbe.lean) |

Here $m$ is a **chosen target**. The visibility guarantee is earned by choosing the degree for that target. It does not assume that the gap is at least $m$. If the band contains no non-vacuum states, a statement about every such state is vacuous. The [single-probe theorem](BestProbe.lean) explicitly requires a slow witness.

## What remains open

The Wilson dynamics must still give the retained inequality for one common positive rate along the required trajectory. Matching the measured limits to a specified physical continuum theory, satisfying the other reconstruction hypotheses and keeping a nonzero excitation are additional obligations. The mass gap, the complete construction and identification of the fields, and the [Clay problem](https://www.claymath.org/wp-content/uploads/2022/06/yangmills.pdf#page=6) are not solved here.

The [source guide](SOURCES.md) credits the existing arguments and distinguishes the authors' recorded verification from this room's replay. See [the two-tick result](TWO.md) for a way to use more observations and [labelled counts](COUNTS.md) for an alternative measurement design.

