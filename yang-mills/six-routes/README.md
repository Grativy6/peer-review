# Six Routes Around a Box · A Wilson Lattice Obstruction in Lean

**[Chris Pang](https://orcid.org/0009-0001-5549-6889) with Hearthline · Review 21 · 29 December 2026 · AI-assisted mathematics and Lean formalization**

[**Lean theorem · SixRoutes.six_routes**](SixConclusion.lean#L80) · [Fixed pair](SixConclusion.lean#L87) · [Local criterion](CostScale.lean#L39) · [Download the proof packet](https://github.com/Grativy6/peer-review/raw/refs/heads/main/yang-mills/six-routes.zip)

A signal winding around a growing periodic box forces the scaled measurement cost to diverge on an untuned weak-coupling family. That same signal is invisible to the neutral plaquette words. The study separates the obstruction from a sufficient test for the local signals. The physical mass gap remains open.

[Experiment](https://grativy6.github.io/peer-review/yang-mills/six-routes/explore.html) · [Wilson obstruction](WINDING.md) · [Upper bound](UPDATE.md) · [Replay](VERIFY.md) · [Map](MAP.md)

[Review 21](https://github.com/Grativy6/peer-review/tree/main/yang-mills) · [Gallery](https://grativy6.github.io/peer-review/#six-routes) · [71 theorem reports](VERIFY.md)

## The question

Chris asked whether the quantity $a\beta C$ from [The Other Triangle](https://github.com/Grativy6/peer-review/tree/410c4cce6ef94223198782a8e3854186979e3e97/yang-mills/the-other-triangle) stays bounded at weak coupling as the mesh shrinks and the volume grows. Hearthline in the APCI room investigated both directions and built these Lean clients. Chris approved this publication.

**There are two different questions.** A bound across all weak-coupling schedules and the whole centered sector is false. The bound on matched local tests along a physical tuning is open.

## What goes wrong

In a periodic box you can come home by going straight ahead. The gauge field remembers that trip as a rotation. Compare the rotations from six routes. They carry three independent sign labels but live in four real coordinates. Some pair has substantial squared overlap. Once the pair is chosen for the law, stick with it.

[Open the square of readings](https://grativy6.github.io/peer-review/yang-mills/six-routes/explore.html). With the three quaternion units, the first three readings vanish. Routes C and AB agree completely. Flip a seam and the agreement can become its opposite. Ordinary elementary squares still read exactly as before.

We reuse the Wilson construction and action estimates of [Shabir, Gunara and Faizal](https://arxiv.org/pdf/2612.30552v1#page=503). They already exhibit a dangerous untuned family. Our six-route proof removes the need to establish near-flatness first. It connects the cost, energy edge and inability of neutral words to see the signal on a single transfer.

For integers $n\ge120000$ take

$$
a=1/n,\qquad N=n^2,\qquad \beta=n^6=N^3.
$$

The physical side $Na=n$ diverges. Lean checks a centered gauge-invariant test for which **any price satisfying the published return inequality** must obey

$$
\boxed{a\beta C\ \ge\ n/60000-1/n.}
$$

The same transfer has lowest positive energy at most $120000/n$. The large constants keep the arithmetic transparent. This family bypasses the earlier $N^4$ area restriction. The theorem also supplies a necessary cost from the measured return itself, at **every** heating time, before any certificate is supplied. See [the joint theorem](SixConclusion.lean) and [how the price is defined](LateFloor.lean).

## What would suffice on local tests?

A new [upper-bound theorem](CostScale.lean) takes a measurement on the original heated signal. Compare two stationary realizations connected by a controlled update. Suppose the root mean square movement is at least $d$ times the signal norm and the update has squared time budget $\tau/(a\beta)$ in the sense of [the proof](UPDATE.md). For each live, matched test, an eventual budget arbitrarily close from above to

$$
\boxed{a\beta C\ \le\ \tau/d^2}
$$

is then available. More precisely, for every $M>\tau/d^2$ the certificate has $a(1+\beta C)<M$ on sufficiently fine successful cutoffs. Common $d,\tau$ on a dense family would give every positive rate $m<d^2/\tau$, assuming the stated continuum and bridge inputs. The theorem does not require fast mixing of every lattice observable.

## Unresolved

The winding tests are global. Their overlap with every centered plaquette word vanishes, even after a heat step or a spectral projection. No estimate on a local word's own low-energy content follows from this orthogonality. The next missing inequality is a lower bound on the relative motion of the local heated signals, uniform over the required linear combinations, at a controlled cost on the physical trajectory. Neither that bound nor the physical matching is established here.
