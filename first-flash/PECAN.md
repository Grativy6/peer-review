# A question for the PECAN bench

[Experiment](https://grativy6.github.io/peer-review/first-flash/explore.html) · [Model and proof](proof.md) · [Engineering’s original model](https://github.com/Grativy6/science-and-engineering/blob/7593dba312158fa863668b64549bf27a025ddd1d/pecan-chip/the-witness/README.md)

**When the flash gets shorter, which observation disappears first?** An optical start, a sensor crossing, a latched sample and a durable record are different events. This is a simulation proposal for the observation path. It makes no change to the permission path.

## The controlled pair

[The Witness](https://github.com/Grativy6/science-and-engineering/blob/7593dba312158fa863668b64549bf27a025ddd1d/pecan-chip/the-witness/engineering.md#L7-L28) already counts a truncated lamp start, permits a missed observation, and separates sensing from granting authority. Its [illustrative 1.125 ms reserve schedule](https://github.com/Grativy6/science-and-engineering/blob/7593dba312158fa863668b64549bf27a025ddd1d/pecan-chip/the-witness/engineering.md#L46-L59) starts with qualification of a latched edge. Preserve that distinction when interpreting the 10 µF and 22 µF controls. Increasing hold-up time can protect a write after acquisition. It cannot recreate a crossing that never occurred.

1. Freeze the event definition, reference clock, source pulse, one-use grant, threshold and observation window. Keep the observation rail ideal in the first comparison. Simulate enough time to see the whole response.
2. Send a unit pulse through each of the two [example paths](README.md). Normalize the threshold to half the final steady response. Compare darkness, a pulse of duration $2T$, and a pulse of duration $T$.
3. Keep an independent simulated optical reference. Log the four events separately, including the first threshold time, any qualification delay and the write completion time. A low lamp command is insufficient evidence about earlier light.
4. Only after this comparison, vary the reserve interruption independently. Compare an acquisition miss against an acquired event whose journal write was interrupted. Both may produce a missing positive record.
5. Restore the same grant state after each simulated restart. An unavailable or incomplete observation leaves the outcome open. Preserve the original one-use rule. No sensor result here grants permission for a retry.

## Predicted results for the ideal fixture

| Trial | Reference saw start | Threshold reached | Earliest crossing | Positive record if latch and write work |
| --- | --- | --- | --- | --- |
| Dark, either path | No | No | None | No |
| Full, A or B | Yes | Yes | $T$ | Yes |
| Short, A | Yes | No | None | No |
| Short, B | Yes | Yes | $T$ | Yes |
| Short, B with write interrupted before any mark | Yes | Yes | $T$ | No |

At the short-pulse boundary the reference input has already fallen when B first crosses. The pulse calculation was exercised. The last column and last row describe a proposed connection to the existing storage model. No integrated controller or hardware test is claimed.

## Discriminating controls

* With a known, fixed timing origin, a signed half-cycle measurement distinguishes the two synthetic paths. Delaying the entire response by one interval reverses that sign without changing the peak. Include this deliberately misaligned control before relying on a phase reference.
* In the ideal short-pulse pair, thresholds above $4/6$ and at most $5/6$ separate the paths. At $3/4$ the two margins are both $1/12$ in normalized amplitude. This margin is specific to the example.
* In a model that samples only on clock edges, sweep relative phase as well as width. Add dark and wrong-route controls, qualification times, noise and supply loss. Mark trials inconclusive if the reference misses the event or cannot assign the route.

The strongest practical recommendation is the existing [common-time-base measurement plan](https://github.com/Grativy6/science-and-engineering/blob/7593dba312158fa863668b64549bf27a025ddd1d/pecan-chip/the-witness/engineering.md#L82-L88) with a deliberate pair of paths that agree in magnitude. Any future physical claim needs measured sensor behavior, a timing reference, an explicit minimum detectable pulse and error rates over a declared operating range. The 1948 frequency observation supplies none of those specifications.
