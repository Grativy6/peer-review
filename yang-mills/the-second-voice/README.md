# The Second Voice

**A common Wilson pair bound from area loss, with a three-clock proof in Lean**  
[Chris Pang](https://orcid.org/0009-0001-5549-6889) with Hearthline · 29 December 2026 · Review 21 · AI-assisted mathematics and Lean formalization

[**Lean · Area law**](AreaLaw.lean#L121) · [Three-clock proof](NoChorus.lean#L45) · [Proof ZIP](https://github.com/Grativy6/peer-review/raw/refs/heads/main/yang-mills/the-second-voice.zip) · [Gallery](https://grativy6.github.io/peer-review/#the-second-voice)

[Try the experiments](https://grativy6.github.io/peer-review/yang-mills/the-second-voice/explore.html) · [Decision and measurement](MEASURE.md) · [Rate proof](PROOF.md) · [Three clocks](CLOCKS.md) · [Replay](VERIFY.md) · [Map](MAP.md)

## The question

Chris asked for the common lower bound on one combination per pair in [Standing Room Only](https://github.com/Grativy6/peer-review/tree/23f09aea8bcefd28b289d66edbf485142dc98801/yang-mills/standing-room). Hearthline in the APCI room derived a way to calculate the best pair test at a given target, a weaker sampling requirement and a formula for the sharp limiting rate. The interacting family's positive lower estimate remains open.

## The fast direction hiding in the data

[Open Hidden phase](https://grativy6.github.io/peer-review/yang-mills/the-second-voice/explore.html). Two pairs each keep 25/64 of their squared size. Adding or subtracting the signals cannot separate the pairs. In fact, every real mixture has the same return at every nonnegative integer power of the same transfer.

Press **Quarter-turn**. Pair A now keeps **1/64**. Pair B still keeps **25/64**, and no complex combination in B does any better. [Lean example](BlindChannel.lean)

This is why one more kind of reading matters. At each of two times measure the squared sizes of $x$, $y$, $x+y$ and $x+\mathrm i y$. They determine the area of the pair, including the part of its correlation that real sums miss.

## A test for the whole family

Choose a first round $j$ and a later round $n$. At an actual lattice site take their prepared winners $u,v$. Compare the area they span with the area after one further block of heat evolution. A block is the smallest whole number of lattice ticks reaching one physical time unit.

Suppose the **fraction of area retained is at most one fixed $c<1$**, with positive starting area, on the following selection of pairs.

1. Successful first rounds occur arbitrarily late.
2. Each such first round has arbitrarily late successful partners.
3. For each such pair there are arbitrarily fine depths, each with arbitrarily large successful volumes.

With the stated matching and unique-vacuum assumptions, this suffices for **some common positive rate**. With the indicated time translations and boost conjugacies, it gives the explicit lower bound

$$
\boxed{m\ge -\tfrac12\log c.}
$$

Consequently, for **every** fixed pair and any $0<d<-\log c$, eventually on fine and large lattices some nonzero combination has squared one-tick movement at least $d\,a$ times its squared size. The winning combination can vary with the site. [Exact theorem](AreaTest.lean#L70)

For example, a recurring area fraction at most one half would give energy at least $(\log 2)/2$ and every pair coefficient below $\log 2$. These numbers illustrate the implication. No physical lattice data have been substituted.

## Why the clocks matter

Without the boost assumption, the pair test can hide a shared slow component. Lean proves that an overestimate of the sharp rate would require a nonzero, normalizable state at the positive bottom energy. The [three-clock argument](CLOCKS.md) rules it out using the release's boost conjugacies and the correct time subgroup. This still permits a continuous energy threshold.

The measured area fraction tends to $e^{-2m_*}$ in the specified order of limits, where $m_*$ is the sharp centered spectral threshold. This includes $m_*=0$. [Area law](AreaLaw.lean#L121)

## Unresolved

The next physical target is to bound the area fraction away from one on the separated pairs above, or to show that it approaches one. The proof supplies neither the physical continuum identification nor that bound. A single successful finite pair cannot settle either question.
