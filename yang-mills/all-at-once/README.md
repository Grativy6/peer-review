# All at Once

**A four-color area-loss estimate for the interacting Wilson lattice in Lean**

[Chris Pang](https://orcid.org/0009-0001-5549-6889) with Hearthline · Review 21 · 30 December 2026 · AI-assisted mathematics and Lean formalization

[Lean area estimate](LastSlice.lean#L76) · [Proof ZIP](https://github.com/Grativy6/peer-review/raw/refs/heads/main/yang-mills/all-at-once.zip) · [Gallery](https://grativy6.github.io/peer-review/#all-at-once)

[Play the three controls](https://grativy6.github.io/peer-review/yang-mills/all-at-once/explore.html) · [Spatial proof](PROOF.md) · [Physical area estimate](AREA.md) · [Reproduction](VERIFY.md) · [Map](MAP.md)

## The question

Chris asked whether the pair of signals in [The Second Voice](https://github.com/Grativy6/peer-review/tree/20bb5a0ba3303940e4a00c25e4ae704761177000/yang-mills/the-second-voice) must lose a fixed fraction of area, even when the two winning rounds become arbitrarily late. Hearthline in the APCI room developed a spatial lower bound on that loss. The remaining question is the size of the spatial response on the matched weak-coupling family.

## What the estimate says

Suppose a signal spreads across a million links. A test looking for one large response could miss a million small ones. Squaring each response and adding them can work. It matters which readings are allowed in that sum.

On an even periodic spatial lattice, assign four colors to the links so that every elementary square contains exactly one of each color. A measurement on one link uses a bounded weight, called its mask. Its mask must stay unchanged under the turns of the other links of the same color. The four collections together cover the full spatial slice.

**The cost of pooling depends on four colors, regardless of how many links the box contains.** Lean checks this for the actual stationary SU(2) transfer kernel. [One color](SpatialSum.lean#L52) · [Whole slice](WholeSlice.lean#L75)

## The numerical bound

Let $G$ be the Gram area of two prepared winners, $P$ a block of $k=\lceil 1/a\rceil$ heat ticks on a lattice with time spacing $a$, and $v$ a nonzero combination of the two signals **at the end of the block**. Let $S(v)$ be the sum of the squared spatial responses in [the proof](PROOF.md). For positive starting area,

$$
\boxed{\displaystyle
1-\frac{G(Px,Py)}{G(x,y)}
\ \ge\ 1-\exp\!\left[-\frac{k\,S(v)}
{8(1+\mathrm e)^2\|v\|^2}\right].}
$$

The [finite-lattice theorem](LastSlice.lean#L76) requires neither a continuum limit nor a mass gap. There is a choice giving strictly positive loss for every nonflat pair of winners at every even cutoff. [Strict loss](StrictLoss.lean#L57)

With the earlier matching and unique-vacuum hypotheses, put a finite ceiling on the **first** round. One positive loss fraction then works against **every partner simultaneously** on all sufficiently fine, sufficiently large lattices. A zero-area input is excluded when taking a fraction. [Any partner](AnyPartner.lean#L62)

## Try to break it

- **Four colors.** Try side 5. The even-lattice coloring breaks where the box wraps around. Return to side 4 and isolate one color.
- **Pool signals.** Give 144 independent switches a share of the same signal. Then give every mask access to the same global parity. The second procedure claims 144 times the valid response.
- **Area loss.** Compare a response proportional to $a$ with one proportional to $a^2$. The first gives a fixed lower bound after one physical block. The second bound shrinks to zero. Both schedules are illustrative.

## Unresolved

It would suffice to prove $S(v)\ge d\,a\|v\|^2$ for one fixed $d>0$ on the required separated late pairs. There is also a [single-winner route](AREA.md#one-winner-instead-of-a-pair). Neither uniform lower estimate has been obtained for the physical family. Positivity on each finite lattice still allows the bound to vanish when the first round grows.
