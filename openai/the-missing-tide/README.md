# The Missing Tide

**Review 22 · [Chris Pang](https://orcid.org/0009-0001-5549-6889) with Hearthline · 1 January 2027 · AI-assisted mathematics and formalization**

**[Closing review · What the compass already knows](CLOSING.md)**

We found no circularity in the use of the direction signs. Paper I supplies them before Paper III reconstructs a path. We also give an explicit input that attains both sensitivity bounds in Paper III’s geometric inverse. The [five-body calculation](compass/README.md) tests a different observation. Access through the original apparatus remains open.

[Open the experiment](https://grativy6.github.io/peer-review/openai/the-missing-tide/explore.html) · [Five-paper report](report.md) · [Lean and Rocq checks](CHECKS.md) · [Original packet](https://github.com/Grativy6/peer-review/raw/refs/heads/main/openai/the-missing-tide.zip) · [OpenAI reviews](https://github.com/Grativy6/peer-review/tree/main/openai)

## A separate reconstruction experiment

Imagine a star of unit mass, one unit away. Replace it with a lighter star half a unit forward and half a unit above the observing plane. Turn the telescope through a circle. At every order of the expansion, the fastest ripple stays exactly the same. Even watching those ripples change along matching radial paths cannot tell which sky you have.

Now keep the **average of the quadratic tide**. One sky gives $+1/4$. The other gives $-1/4$.

| What changed? | First sky | Second sky |
|---|---:|---:|
| Position | $(1,0,0)$ | $(1/2,0,1/2)$ |
| Mass and distance | $1$ | $1/\sqrt2$ |
| Quadratic tide along the first axis | $1$ | $1/2$ |
| Quadratic tide along the perpendicular axis | $-1/2$ | $-1$ |
| Half their difference | $3/4$ | $3/4$ |
| Half their sum | $1/4$ | $-1/4$ |

The reader kept the difference. **The distance was in the sum.**

Paper III already identifies the ambiguity and uses transverse motion to resolve it. We ask what becomes possible when that motion is missing. Our [static repair](REPAIR.md) works for any known finite number of distinct, nonzero projected nodes. It uses frequencies within the Taylor orders already on the page.

## How much more do we have to measure?

Suppose we already know the projected nodes and weights, as in the paper. To recover all distances from the next planar band, **one extra real number per star** is sufficient and necessary for exact linear measurements, even if an observer chooses each question after hearing the previous answer.

Now take away the average entirely. Let the instrument rotate a tilted probe and report only what changes around a turn. For three stars, two skies can agree through degree three in the expansion while having different averages. Degree four always suffices to tell their signed heights apart. With a known number $p$ of sites, the sharp worst-case cutoff for these extra static observations is **degree $p+1$**.

[Play Two skies](https://grativy6.github.io/peer-review/openai/the-missing-tide/explore.html#skies) · [Why the threshold is sharp](SHARPNESS.md)

## Can the three bodies read it?

The raw interaction carries the average. The paper’s yaw derivative drops a constant. For a particular two-site family the missing answer also rides on a slower ripple one degree later. Four drift readings can isolate it from a second ripple that spoils the obvious shortcut. [Inside the encounter](ENCOUNTER.md) separates the checked algebra, our argument for the calibrated signal and the remaining work for general skies.

In **Move a star**, alternate between the reference and the top of the arc. In **Hear the turn**, try the blind angle and move the sky setting. A visible ripple can survive even when the one needed to answer the question is gone.

## One question across five papers

The [December 31 release](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/history.md#december-31-2026) groups these as family 391. We used the December 29 manuscripts at [a2bbc6f](https://github.com/openai/math/commit/a2bbc6fd79ca59f967fa6599169d1e688ca75185).

| Paper | What does the construction have to preserve? | Our check |
|---|---|---|
| [I · Sharp phase-volume thresholds](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/preprints/Sharp-phase-volume-thresholds-for-Newtonian-explosion-and-superhyperbolic-escape-December-29-2026/build/main.tex#L129-L180) | Enough launches survive infinitely many flights, on the right clock. | [Flux and flight times](LAUNCH.md) |
| [II · Symplectic approximation and scattering](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/preprints/Symplectic-approximation-and-scattering-in-the-Newtonian-three-body-problem-December-29-2026/build/main.tex#L436-L507) | A sensitivity computed by differentiation must give a signal at accessible positions. | [Three measurements at finite depth](LAUNCH.md) |
| [III · Tidal observation and steering](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/preprints/Tidal-observation-and-steering-in-the-Newtonian-N-body-problem-December-29-2026/build/main.tex#L380-L432) | A signal in the gravitational potential must survive the actual readout. | [Recovery](REPAIR.md), [sharp cutoff](SHARPNESS.md) and [gate test](ENCOUNTER.md) |
| [IV · Universal computation and algorithmic randomness](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/preprints/Universal-computation-and-algorithmic-randomness-in-Newtonian-gravity-December-29-2026/build/main.tex#L119-L204) | A simulation must pay for the probability of programs still unseen. | [The missing probability](WINDOWS.md) |
| [V · Newtonian explosions and superlinear escape in the semiclassical limit](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/preprints/Newtonian-explosions-and-superlinear-escape-in-the-semiclassical-limit-December-29-2026/build/main.tex#L6647-L6690) | Finite detectors must account for what escaped their windows. | [Two windows and the order of limits](WINDOWS.md) |

These are focused checks. The formal proofs concern our reconstruction and filter algebra. The five manuscripts’ dynamics, numerical certificates and semiclassical analysis have not been independently verified in full.

Chris chose the family and asked whether the proposed measurement could actually be extracted. Hearthline, with scoped AI assistance, prepared the mathematics, formalizations, tests and review. The Newtonian construction and the original radial example belong to the cited papers.
