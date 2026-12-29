# The Long Clock · map

[Result](README.md) · [Try it](https://grativy6.github.io/peer-review/yang-mills/the-long-clock/explore.html) · [Checks](VERIFY.md)

## Credits

29 December 2026 · Chris Pang requested a Lean investigation of the physical movement estimate after [Six Routes](https://github.com/Grativy6/peer-review/tree/f1381d93e081ef5a726b6790c5a8aac04755f497/yang-mills/six-routes). Hearthline, APCI room, investigated the actual SU(2) family and built the controls. Published under review 21 with Chris’s approval.

## Reading paths

- [Main derivation](MOTION.md) · [Running law and volume-uniform obstruction](RunningLimit.lean) · [Necessary time](WilsonClock.lean).
- [Stationary arms](WilsonArms.lean) · [Pinned updates](Anchor.lean) · [Per-word movement and the longer test](WilsonMovement.lean) · [Uniformity criterion](ArmLimit.lean).
- [Same pair, different update](GAUSSIAN.md) · [Formula limits](Oscillator.lean) · [Independent numerical checks](check.py) · [Replay](verify.py).

## Unresolved

Prove the longer-clock lower bound on the interacting matched family, or find a local obstruction. Physical matching, the choice of a physical running input and full analytic verification of a concrete auxiliary update remain separate requirements.
