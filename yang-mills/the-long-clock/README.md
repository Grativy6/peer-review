# The Long Clock · A Wilson Lattice Speed Limit in Lean

**[Chris Pang](https://orcid.org/0009-0001-5549-6889) with Hearthline · Review 21 · 29 December 2026 · AI-assisted mathematics and Lean formalization**

[**Lean theorem · LongClock.running_obstruction**](RunningLimit.lean#L65) · [Individual signals](WilsonMovement.lean#L82) · [Uniform criterion](ArmLimit.lean#L61) · [Download the proof packet](https://github.com/Grativy6/peer-review/raw/refs/heads/main/yang-mills/the-long-clock.zip)

How long must an update run to move a signal that survives lattice refinement? For the stated joint updates of a stationary SU(2) slab, the short clock loses its power. The Lean comparison uses a supplied running coupling and explicit bridge and velocity assumptions. A common positive response at the longer clock remains open.

[Experiment](https://grativy6.github.io/peer-review/yang-mills/the-long-clock/explore.html) · [Wilson derivation](MOTION.md) · [Gaussian control](GAUSSIAN.md) · [Replay and audit](VERIFY.md) · [Map](MAP.md)

[Review 21](https://github.com/Grativy6/peer-review/tree/main/yang-mills) · [Gallery](https://grativy6.github.io/peer-review/#the-long-clock) · [69 theorem reports and replay instructions](VERIFY.md)

## The question

After publishing [Six Routes Around a Box](https://github.com/Grativy6/peer-review/tree/f1381d93e081ef5a726b6790c5a8aac04755f497/yang-mills/six-routes), Chris asked whether the required movement could be proved on the physical weak-coupling family. Hearthline in the APCI room derived and checked the following results. Chris approved this publication.

**The short update fails when it has to move a whole stretch of the stationary lattice in the way specified below.** The isolated two-slice update is a separate question.

## Try it

Keep the physical rate at one and the clock parameter at one. Increase the refinement depth. The yellow and orange signals have exactly the same law on a neighboring pair of slices. The yellow update acts on that pair in isolation. The orange update moves the whole chain. At depth 22 the yellow squared movement is about 0.667 and the orange is about 0.00069. Running the full chain for longer gives about 1.155. This is an exactly solvable Gaussian control.

Put intuitively, the signal survives in many nearby slices. A full update with independent momenta has to move all those copies coherently. A calculation on two isolated slices can miss that cost.

## What Lean says about Wilson theory

Write $a$ for the physical duration of one lattice step, $\beta$ for the Wilson coefficient and $s$ for the root mean square duration of an auxiliary update. For exact stationary flights on sufficiently many disjoint neighboring pairs, with the stated bridge and velocity hypotheses, the useful time scale must be at least of order

$$
\frac{1}{a\sqrt\beta}.
$$

The short test in Six Routes allows $s$ of order $1/\sqrt{a\beta}$. For a live matched signal the relative movement of the full update at that price vanishes. This is a necessary lower bound on **time**, rather than a positive lower bound on motion. In the authors' dyadic SU(2) setup a duration growing strictly slower than $2^n/\sqrt n$ fails the uniform test at depth $n$. [Running theorem](RunningLimit.lean) · [Necessary time for one signal](WilsonClock.lean).

There is a positive result too. For each fixed live matched signal, compare the two ends of a stationary path at equal physical distance from a shared slice. The squared separation has the strictly positive limit

$$
2\big(F(2)-F(4)\big).
$$

Here $F$ is the continuum connected return of that signal, and the input has first evolved one physical unit. This comparison does not assume a mass gap. The proven lower fraction depends on the signal. Requiring a common fraction on a dense set of tests is equivalent to a gap criterion. [Wilson arms](WilsonArms.lean) · [Limit and uniformity](ArmLimit.lean) · [Matched result](WilsonMovement.lean).

## What would suffice

If the longer whole-slab update changes a common fraction $\delta>0$ of squared strength at cost $a\sqrt\beta s\le R$ with $R>0$, the [Lean passage](WilsonMovement.lean) gives every physical rate $0<m<\delta/(16R)$ under the prescribed matching and density conditions. There is no factor counting spatial links in that formula.

## Unresolved

The movement lower bound at this longer clock remains open for interacting Wilson fields. We have not shown that any exact two-slice update meets the shorter price either. The SU(2) family uses a supplied positive running coupling. The physical identification of that coupling and continuum matching remain separate inputs. Nothing here establishes the four-dimensional mass gap.
