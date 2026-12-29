# One more tick · Reading map

[Overview](README.md) · [Explore](https://grativy6.github.io/peer-review/yang-mills/one-more-tick/explore.html) · [What passed](VERIFY.md) · [Sources](SOURCES.md)

## Credits

28–29 December 2026 · Chris Pang asked for a replacement for thin winding loops and a complete Lean replay. Hearthline in the APCI room developed the proof clients and illustration. Chris Pang approved this release. The upstream proof project is a separate dependency.

## Choose the question

| Question | Human argument | Lean entry points |
|---|---|---|
| What do we measure? | [The rows and their price](MEASURE.md) | [Tilt](Tilt.lean), [WilsonTilt](WilsonTilt.lean), [TorusProbes](TorusProbes.lean) |
| Can low energy hide? | [Whole-band estimate and a single optimizer](MEASURE.md) | [LowWindow](LowWindow.lean), [BandReader](BandReader.lean), [BandLimit](BandLimit.lean), [BestProbe](BestProbe.lean), [Signal](Signal.lean) |
| How much margin is needed? | [One-rate comparison](BRIDGE.md) | [PositiveCompression](PositiveCompression.lean), [WilsonBridge](WilsonBridge.lean), [TrialProbe](TrialProbe.lean) |
| What can the second reading settle? | [Hidden direction and worst completion](TWO.md) | [TwoTick](TwoTick.lean), [Bench](Bench.lean) |
| Can we reuse one matrix over time? | [One extra number](CLOCK.md) | [FiniteClock](FiniteClock.lean), [MatrixSamples](MatrixSamples.lean), [TorusClock](TorusClock.lean), [OrderedProbe](OrderedProbe.lean) |
| Could we record counts? | [A second instrument](COUNTS.md) | [ShiftedKernel](ShiftedKernel.lean), [FiniteReader](FiniteReader.lean), [CountReadout](CountReadout.lean), [ShiftPrice](ShiftPrice.lean) |

[Exact controls](checks.py) · [Offline replay](verify.py) · [Source inventory](inventory.json)

## Unresolved

Verify the uniform retained inequality, match the physical clocks and field moments, preserve a nonzero excitation and establish the remaining reconstruction assumptions. Independent review of the paper-to-model interpretation and a feasible numerical measurement design remain open.

