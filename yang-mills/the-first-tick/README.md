# The First Tick

**Review 21 · [Chris Pang](https://orcid.org/0009-0001-5549-6889) with Hearthline · 31 December 2026 · AI-assisted research and formalization**

[**Try the clock**](https://grativy6.github.io/peer-review/yang-mills/the-first-tick/explore.html) · [Hand argument](PROOF.md) · [Exact arithmetic](NUMBERS.md) · [Proof map](MAP.md) · [Sources](SOURCES.md) · [Verification](VERIFY.md) · [Download](https://github.com/Grativy6/peer-review/raw/refs/heads/main/yang-mills/the-first-tick.zip) · [Gallery](https://grativy6.github.io/peer-review/#the-first-tick)

Chris Pang asked how long the little square from [Four Long Loops](https://grativy6.github.io/peer-review/yang-mills/four-long-loops/explore.html) remembers itself in physical time. We offer this argument for independent review. The interacting weak-coupling comparison in §§2–6 is a hand proof. The kernel checks cover its downstream implications and estimates.

**Our proposed answer for a square that stays one cell wide is about 0.1702 of a lattice tick to half strength.** Its physical half time shrinks with the grid. At every fixed positive physical wait the normalized return tends to zero. This concerns a Euclidean autocorrelation. It is not a particle lifetime.

## Which square and which clock?

Use a centered elementary spatial plaquette in pure SU(2) Wilson theory. Subtract the equilibrium mean of its half trace. Compare the result at the same spatial position after $k$ time steps and divide by its initial variance. A return of 1 means perfect correlation. A return of 0 means zero covariance. Neither number is a probability of remembering.

We take the stationary ground-state limit in the time direction first. The weak-coupling parameter $\beta$ then tends to infinity. The spatial side in lattice units must be at least $2\lfloor\beta^{1/24}\rfloor$. The mesh $a$ tends to zero. The preceding four-loop stack inherits the answer under its additional size and coupling assumptions. At fixed physical volume and logarithmic running a square one cell wide has physical area $a^2$.

| Elapsed ticks | Limiting normalized correlation |
|---:|---:|
| 0 | 100% |
| Between 0.170166 and 0.170289 | Crosses 50% |
| 1 | About 1.8975% |
| 2 | About 0.04975% |
| 4 | About 0.000147% |

The fractional value uses the positive transfer operator raised to a real power. Looking only at whole ticks, the first reading below half is eventually tick one. The values use a limiting integral. There is no calibrated threshold here for how fine a particular simulation has to be.

## Why the answer can be so short

1. **Keep the square, shrink the cell.** At short distances the proposed local comparison reduces the leading plaquette fluctuations to three colors of a free lattice curl. It retains the entire spread of lattice frequencies. A one-cell observable gives substantial weight to very fast fluctuations.
2. **Make the clock finer.** The return cannot increase with Euclidean separation. Fix a tolerance and find a finite tick where the limiting curve is below half that tolerance. On sufficiently fine grids the interacting return is then below the tolerance at that tick, hence at every later one.
3. **Hold the physical wait still.** Even a tiny fixed wait eventually contains more ticks than that cutoff. This argument sends the normalized return to zero without extrapolating perturbation theory out to the full physical distance.

The [calculation](PROOF.md) proposes a uniform absolute error of order $(\log\beta)^2\beta^{-1/48}$ in the return. The short-distance comparison is the part most in need of scrutiny. The exact walk count, quadrature interval and kernel checks cannot establish it by themselves.

## What happened to the mass?

Let $H$ measure energy above vacuum. A positive return at physical time $t$ is an average of $e^{-tE}$ against the prepared signal's spectral weights. For any fixed $E_*>0$, the fraction of this normalized signal at energies at most $E_*$ is bounded by its return at $t$ times $e^{tE_*}$. So the proposed limit sends that fraction to zero too. This strengthens the earlier one-tick window result by locating the loss at **every fixed physical energy cutoff**.

A tiny amount of low-energy weight can still determine the eventual decay rate on each grid. [Two explicit spectral examples](NUMBERS.md#4-how-a-slow-tail-survives-this-calculation) have the same limiting curve and different gap behavior. The result neither proves a Yang–Mills gap nor excludes it.

## Unresolved

Four loops can recover a small square, but a square whose area vanishes can itself lose the part we wanted to hear. The next physical comparison should keep a nonzero scale fixed before refining. One option is to prepare the signal for a fixed positive Euclidean time, normalize what survives, then compare it after another fixed wait. This asks for a ratio of two small quantities. Our absolute error bound cannot answer that ratio. A suitable renormalized or physically smeared family and control of all relevant directions would still be needed.
