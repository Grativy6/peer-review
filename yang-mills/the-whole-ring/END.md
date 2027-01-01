# Where geometry stops and the spectrum begins

[Reading](README.md) · [Bare ring](ENERGY.md) · [Complete box](BOX.md)

## The general answer for a normalized signal

For a centered unit signal $f_a$ write $\nu_a$ for its probability distribution over physical energies and
$$
C_a(t)=\int_0^\infty e^{-tE}\,d\nu_a(E).
$$
This uses a positive transfer and its Hamiltonian, with finite energy spectral values. In the vacuum sector with a unique ground state, centering removes the vacuum line. For every $t>0$ and $B\ge0$,
$$
 e^{-tB}\nu_a([0,B])\le C_a(t)\le \nu_a([0,B])+e^{-tB}.
$$
Just split the integral. This simple bound gives a complete classification.

- A return tending to zero at **one** fixed positive physical time is equivalent to loss of all weight in every fixed finite energy window. It then tends to zero at **every** fixed positive physical time.
- A positive lower limit at **one** such time is equivalent to some fixed finite window retaining a fixed positive fraction eventually. It then has positive lower limit at every such time. The lower constants may depend on time.
- A sequence need not converge. The same alternatives on subsequences describe its different outcomes. For a class of readers the equivalence holds for the supremum by the same inequalities, even if maximizers change.

For example, if the return is at least $c>0$, take $B=\log(2/c)/t$. At least $c/2$ of the energy weight is in that window. In the other direction a weight $\delta$ there guarantees at least $\delta e^{-tB}$ at the chosen time.

The [bare fundamental ring](ENERGY.md) is in the first class, even when its physical perimeter is fixed. The [box decoder](BOX.md) has a different conclusion. For every target $f_a$ in the box it gives a ring function whose law, and thus whose memory, is exactly that of $f_a$. The optimal return over the ring record is at least the optimal one over the box. The rest of the band may carry still more. The ring geometry alone cannot decide whether those target weights stay in a bounded energy window.

## A terminal diagnostic for the mass question

In any fixed theory with a nonnegative self-adjoint $H$ and vacuum line removed, take any class of vectors dense in that complement, allowing finite linear combinations if only its span was dense. For any fixed $t>0$,
$$
\sup_{f\ne0}\frac{\langle f,e^{-tH} f\rangle}{\|f\|^2}=e^{-t\Delta},
\qquad \Delta=\inf\operatorname{spec}(H|_{\Omega^\perp}).
$$
The upper bound is spectral calculus. For the lower bound take a unit vector in a nonzero spectral window within $\epsilon$ of the edge, approximate it from the class, and let $\epsilon$ decrease to zero. This includes continuous spectrum. Thus for a complete class the price is determined by **one fixed physical separation and an optimization over states**. No repeated choice of a finer contour is required.

Two cautions about using this result here matter.

1. At finite spacing the decoder recovers a box. It does not imply that box functions on a single spatial slice are dense in the whole physical Hilbert space. In continuum relativistic field theory the Reeh–Schlieder theorem gives a density statement for the appropriate local field algebra on an open spacetime region in the vacuum representation. Applying it to a particular lattice-to-continuum transfer requires compatible states and operations. Pointwise convergence for each probe alone does not interchange a supremum and a limit.
2. A nonvanishing return of one detector puts some weight at bounded energy. A mass gap demands exclusion of energies arbitrarily close to zero throughout the nonvacuum sector. Opposite ends of the energy distribution are involved. Adding an orthogonal mode at energy $\epsilon$ leaves all readings on the original sector unchanged and can lower its enlarged spectral edge to $\epsilon$. This is a spectral control illustrating the need for coverage. It is not a second Yang–Mills model.

## What the finite decoder transports through a continuum construction

There is a precise application before any choice of continuum phase. Specialize the [periodic Wilson specification](https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/PublicWilson.lean#L20-L90) to the defining SU(2) image. Its Wilson density is positive with respect to Haar on a finite torus. The [regularity fields](https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/ChallengeSpec.lean#L11-L24) require gauge-invariant continuous insertions with a fixed finite stencil per token.

Take a compact patch strictly inside the decoded spacetime box. For any fixed finite list of these tokens, sufficiently fine spacing fits all their stencils inside the box. Assume the surrounding annulus fits in the chosen period cell. At each finite cutoff the determinant test fails only on a null set. Thus each insertion supported on that patch is a measurable function of the scalar ring data, and the corresponding finite smeared sums agree exactly. For separated insertions one may use translated boxes at the different locations. The same identity carries through the given mesh limit at fixed volume and the supplied volume subsequence. Rounding the physical lengths changes the containing geometry slightly, without changing the exact recovery for the covered insertions.

This is an inheritance statement about specified observable functions. The decoder needs the insertion rule, including its normalization. The [hierarchy](https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/ChallengeSpec.lean#L124-L143) separates the mixed correlations from the selected continuation. No phase choice, cyclicity, spectral estimate or commutation of the limits is furnished by a matrix identity.

## Verdict

Forcing the observer to use only a bare macroscopic outline eliminates low-energy information. Allowing sufficiently many joint ring measurements in a fixed band removes that obstruction completely for local box targets, with growing information cost. The remaining unknown is the actual spectrum of the field and its matched local observables. It cannot be settled by geometry alone.
