# Four Long Loops

**Review 21 · [Chris Pang](https://orcid.org/0009-0001-5549-6889) with Hearthline · 31 December 2026 · AI-assisted mathematics and formalization**

[**Play the corner**](https://grativy6.github.io/peer-review/yang-mills/four-long-loops/explore.html) · [Conditional estimates](PROOF.md) · [Why the square stays visible](RETURN.md) · [Proof map](MAP.md) · [Sources](SOURCES.md) · [Reproduce](VERIFY.md) · [Download](https://github.com/Grativy6/peer-review/raw/refs/heads/main/yang-mills/four-long-loops.zip) · [Gallery](https://grativy6.github.io/peer-review/#four-long-loops)

Chris Pang asked where to look for the energy cost of an interacting field after [The Price of a Difference](https://grativy6.github.io/peer-review/yang-mills/the-price-of-a-difference/explore.html). These are pencil arguments about the finite Wilson law, with paired algebra checks. The physical mass gap remains open.

## A ring has a neighbor

Move the upper edge of a big rectangular loop up one step. Move its right edge right one step. Do both. Include the original. You have four loops. The only part enclosed by both changes is a tiny square at the far corner.

If you keep the full rotations, multiply in the right order and most of the journeys cancel. If you keep only one number from each rotation, you can lose the corner. In fact four zero readings can come from a corner reading of either +1 or −1.

**But the product of the four numbers has a memory that every triple can lose.** Four long trails can carry a short-distance signal across a time step even when every fixed choice of three trails becomes useless for that task. This is a difference between one observation of four numbers and an average over field configurations.

## What we found in the interacting model

On a finite periodic cubic spatial lattice take the pure fundamental SU(2) Wilson transfer in ground-state coordinates. Take time spacing $a$, coupling parameter $\beta\ge1$, spatial side $N$, and the stationary process with infinite Euclidean time extent. The reading on a loop is half the real trace of its ordered product. We use the original action.

Build a stack of $M$ groups of four loops at different heights. Each reaches the **same** elementary square in the bottom plane by vertical connections at its corners. Each long side has at least $L$ links. One convenient choice is $M=L$ and $N\ge 2L+4$. Allow $\beta=O(\log L)$, including fixed $\beta$. The following conclusions concern $L$ tending to infinity. There is no upper bound on the surrounding box size.

| What is kept at a single time | What can pass to the whole next slice |
|---|---|
| Any predetermined three readings per group, jointly processed in any square-integrable way | After centering and normalizing, the one-step output norm goes to zero, uniformly over these readers. |
| All four, multiplied within each group, then averaged and scaled by 64 | The result approaches the target square in relative centered mean square. Its normalized one-step return has lower limit at least $1/7801$. |

The first statement even allows the three full ordered matrices per group. The discarded reading must be chosen without looking at the missing data. The second uses scalar traces only. The lower bound is deliberately loose. Both statements are hand derivations under the stated finite-lattice normalization. See the [estimates](PROOF.md) and [independent return argument](RETURN.md).

## Why 64?

At one height the four scalar readings have the form

$$
\tau(X),\quad \tau(Y),\quad \tau(XZ),\quad \tau(YHZ),
$$

where $\tau$ is the real coordinate of a unit quaternion, and $\tau(H)$ is the corner reading. The three long random rotations $X,Y,Z$ would be independent uniform rotations in the ideal comparison. Any triple is then independent uniform, whatever $H$ is. For example, given $X$ and $XZ$ we can recover $Z$, but $YHZ$ still has a fresh uniform $Y$.

Multiplying the four readings and averaging uses each of the three random rotations twice. A uniform unit quaternion has four coordinates with second moment $1/4$ each and zero cross moments. Averaging out the three rotations therefore gives

$$
\mathbb E[\tau(X)\tau(Y)\tau(XZ)\tau(YHZ)]=\frac{\tau(H)}{4^3}.
$$

The actual conditional Wilson rotations have a bias. We bound that bias before taking any limit. Uniform rotations are a comparison used in the proof. They are not the assumed law of the interacting field.

## What this says about mass

The transfer is $S=e^{-aH_{\rm phys}}$ on the physical sector, with the vacuum normalized to eigenvalue one. An observation that becomes nearly orthogonal to everything one step later is a poor way to look for low energies. A nonlinear combination can undo that blindness.

For the centered elementary square normalized to a unit state, at least **one part in 15,601** of its squared spectral weight lies at energies at most $\log(15602)/a$. The product construction approaches that state's spectral readings. In contrast, every normalized three-reading test described above loses all weight in this same window in the limit.

That window grows when $a$ shrinks. The result supplies neither a fixed physical upper window nor a positive lower edge. A large one-step return is compatible with many different long-time decay rates.

A practical consequence for a mass search is that one can replace a local plaquette by four long loops in positive-time correlations with controlled absolute error. The [one-height bound](PROOF.md#positive-time-replacement) decays faster than any inverse power of $L$ in the stated regime. That can pay for polynomial coefficients. The same logic does not pay for an arbitrarily small normalization, a coincident product, or a simultaneous infinite-time limit.

## Unresolved

The next physical question concerns **how long** the recovered channel lasts at fixed physical separations, on the same matched family. Establishing a common spectral lower bound requires control of a total set of physical directions. One local square is insufficient.
