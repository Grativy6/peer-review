# How long does a positive rate last?

[Overview](README.md) · [Spatial comparison](PROOF.md) · [Lean statement](WinningRate.lean#L63) · [Proof audit](VERIFY.md)

## The order of the question

On the actual finite Wilson family we have a strictly positive response at each nonzero centered entry. This alone allows both the rate and the chosen turn to change with the site and round.

The second theorem fixes any round horizon $N$ *first*. It gives a rate common to all rounds up to $N$ on sufficiently fine, sufficiently large lattices. It uses the heat evolution and matching assumptions below. It is a separate route to positivity, with no need to identify a particular spatial turn.

## Inputs

Use [The Last Signal](https://github.com/Grativy6/peer-review/tree/e317ea4b8161c55aea8c15a4d8cf4e90bf568e3a/yang-mills/last-signal/WILSON.md) with $D$ a nonnegative self-adjoint continuum generator and $x_j\ne0$ a countable family whose complex span is dense in the orthogonal complement of $\Omega$. The fixed-window proof assumes $\ker D=\mathbb C\Omega$. The whole-sector implications use a unit vacuum in the kernel and recover uniqueness from their stronger estimates.

For each lattice site $i=(d,v)$ use the stationary SU(2) Wilson data of [The Long Clock](https://github.com/Grativy6/peer-review/tree/e317ea4b8161c55aea8c15a4d8cf4e90bf568e3a/yang-mills/the-long-clock/WilsonRun.lean). The compatible lattice has $a=A/2^d$, side $(v+2)2^d$ and $\beta=4/u_d^2$. The results apply to this family at positive coupling, including any supplied physical running trajectory. They do not construct the trajectory or the continuum field match.

Each fixed label's lattice return must converge at time one to a finite value and at every positive even integer $s$ to

$$
F_j(s)=\operatorname{Re}\langle x_j,e^{-sD}x_j\rangle.
$$

Take volume to infinity within each depth, then let depth increase. The order permits the volume threshold to depend on depth. No bound on the convergence speed over all labels is assumed.

## Explicit finite roster

The winner at round $n$ has label at most $n$. Write $f_j(n)=F_j(2n+2)/(1+F_j(2))$. Define

$$
b_N=\max_{0\le j\le N}\frac{F_j(2N+6)}{F_j(2N+4)},\qquad
m_N=-\tfrac12\log b_N.
$$

Heat injectivity gives positive denominators. An equality between adjacent returns would make a nonzero heated vector fixed by a positive-time step. The authors' single-step kernel theorem puts that vector in the vacuum line, contrary to orthogonality. Each of the finitely many ratios is therefore strictly below one.

Log-convexity makes each label's successive ratios nondecreasing. For $n\le N$ every candidate therefore satisfies

$$
F_j(2n+6)\le b_N F_j(2n+4)<e^{-2t}F_j(2n+4)
\qquad(0<t<m_N).
$$

On the lattice put $k=\lceil1/a\rceil$ and prepare the actual winner for $(n+2)k$ ticks. A miss of the adjacent-slice test forces the next two-unit return to be at least $e^{-2t(1+a)}$ times the current return by the [forward bracket](https://github.com/Grativy6/peer-review/tree/e317ea4b8161c55aea8c15a4d8cf4e90bf568e3a/yang-mills/last-signal/OneStep.lean). At fixed $j,n$ the last strict inequality eventually rules this out. Taking a finite intersection over candidates and rounds handles all local choices, ties included. [FiniteWindow](FiniteWindow.lean)

Consequently for any $0<t<m_N$ the same inequality

$$
J_{i,n}\ge2(1-e^{-ta_i})\|Y_{i,n}\|^2
$$

holds eventually for every $n\le N$. For $t_N=m_N/2$ and sufficiently fine lattices, $0<t_N a_i\le1$. Since $s\le2(1-e^{-s})$ on $[0,1]$, and each prepared norm is eventually positive, [positive_window](WinningRate.lean#L63) gives

$$
0<t_N a_i\|Y_{i,n}\|^2\le J_{i,n}.
$$

The finite roster defines a rate using limiting readings. A finite computer run alone cannot establish those limits or the cutoff at which the theorem applies.

## What happens as the horizon grows

The numbers $b_N$ converge to the supremum $b$ of all label-time ratios. Each is at most $b$. Any one ratio is eventually covered because the roster grows and each sequence of ratios is nondecreasing. Hence $m_N\to-\tfrac12\log b$. For $m>0$, the continuum spectral conclusion at $m$ is equivalent to $m\le m_N$ for **every** $N$. [Roster](Roster.lean) · [Exact remaining condition](FiniteWindow.lean#L114)

For a control, take independent diagonal modes with two-unit retentions $r_j=1-1/(j+2)$ and one separate vacuum. Each $m_N=-\tfrac12\log r_N$ is positive, yet they decrease to zero. This is a heat-model example only.

## A spatial target that would close the estimate

For a fixed $d>0$ seek a single-link turn on each successful site with size at most $1/\sqrt{3\beta}$ and

$$
R_h^2\ \ge\ d\,a\|Y\|^2.
$$

Success must occur for arbitrarily late rounds on cofinal sites. Precisely, for every minimum round and minimum depth there is a depth beyond that threshold with arbitrarily large volumes admitting such a round. The turn, link and round can depend on the site. [one_turn_suffices](WinningRate.lean#L107) then gives the continuum conclusion at $d/[2(1+\mathrm e)^2]$. No unique-vacuum hypothesis is required for this implication.

More generally allow a fixed collective translation per test with $\beta\sum b_e^2\le L$. The same response gives rate $d/[2(1+e^{9L})^2]$. If no positive spectral conclusion holds, then for any fixed budget $L$ and $d>0$, all sufficiently late rounds on all sufficiently fine and large sites obey $R_h^2<d\,a\|Y\|^2$ simultaneously for every permitted turn. [SpatialTest](SpatialTest.lean)

## Unresolved

We have no proof that the actual physical family meets this cofinal spatial target. It is sufficient and can miss distributed signals. A failure of the spatial test alone cannot disprove the mass gap. The precise rate question is whether the limiting roster retention stays strictly below one.
