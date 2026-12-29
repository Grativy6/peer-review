# One more number at time zero

[Overview](README.md) · [Finite matrix theorem](OrderedProbe.lean) · [Probe bank](MEASURE.md)

## Why the matrix can be reused

Start with $v$, its retained component $x_0=Pv$, and the finite recurrence $x_{n+1}=PS x_n$. The true state is $v_n=S^n v$. Even if $P$ and $S$ do not commute, symmetry gives $\|(I-P)S\|\le\epsilon$ from the discarded-column bound $\|S(I-P)\|\le\epsilon$.

Write $d_n=\|P v_n-x_n\|$. The first error obeys $d_1\le\epsilon\|v\|$. For $n\ge1$,

$$
d_{n+1}\le d_n+\epsilon\|(I-P)v_n\|
          \le d_n+\epsilon^2\|v\|.
$$

It costs two crossings for a hidden excursion to get counted again. Bounding the final unmeasured component as well,

$$
\|S^n v-x_n\|\le [2\epsilon+(n-1)\epsilon^2]\|v\|,\qquad n\ge1.
$$

At $\epsilon=am/2$ and $na\le T$ this is at most $a(m+Tm^2/4)\|v\|$. Thus even though the number of ticks grows like $1/a$, the error goes to zero at fixed physical horizon. This is proved in [FiniteClock](FiniteClock.lean). It is unsafe to extrapolate that estimate to all times at a fixed cutoff.

## Why a zero reading matters

For an arbitrary input, keep its projected coordinates and the scalar $r_v=\|v-Pv\|^2$. With $A=PSP$ on the retained space, read

$$
F_v(n)=\operatorname{Re}\langle Pv,A^n Pv\rangle+\mathbf1_{\{n=0\}}r_v.
$$

The extra scalar pays for the initial squared norm. At a positive number of ticks there is no correction term in the finite measurement. The omitted component may have contributed physically at later times. The bound above pays for that error. In particular $F_v(0)=\|v\|^2$, even when the starting vector lies wholly outside the retained space.

The number is necessary in general. In a direct sum with a hidden coordinate of multiplier $\epsilon\to0$, the zero vector and a hidden unit vector have the same retained coordinates and the same vanishing positive-time limits. Their initial norms are different. For a starting vector already in the span, the extra scalar is zero.

The requirement concerns each tested diagonal sample. A single scalar for an entire collection would generally lose information. A mixed pairing would require the corresponding omitted cross term or suitable polarization data.

## The conditional continuum step

In the release's sampled comparison, physical time $k$ is a nonnegative integer, and the tick is $\lfloor k/a_i\rfloor$. Keep the zero correction whenever that tick is zero. For each fixed $k$ the full and finite readings differ by at most

$$
a_i(m+k m^2/4)\|v_i\|^2.
$$

Convergence of the zero sample implies bounded squared norms. Hence **convergence of all the finite readings to the prescribed values is equivalent to convergence of all the original readings to those values**. This includes sequences of changing Hilbert spaces. [MatrixSamples.comparison](MatrixSamples.lean) proves both directions. This is a statement about the same sequence and the same physical clock.

[TorusClock](TorusClock.lean) constructs the lattice instances from the full Wilson probe theorem. [OrderedProbe.finite_matrix_threshold](OrderedProbe.lean) applies the authors' sampled transfer threshold to the actual ordered-moment construction. The following assumptions remain.

- A supplied continuum moment family with the stated normalization, reflection positivity, time covariance and clustering. The chosen group, finite representation, lattice schedule and compatible step durations satisfy the stated hypotheses.
- One common $m>0$, and eventually an admissible degree and projection at each lattice with the retained **one-rate** inequality. The finite spaces can be chosen on each lattice. The inequality on them is still a hypothesis.
- On the countable form-dense family supplied by the release, a centered sequence of test vectors for each test, and convergence of the finite readings (including zero) to the prescribed connected moments.
- A nonvanishing norm witness for at least one of those tests.

With these data the same continuum spectral conclusion follows, including a rank-one vacuum, a nonempty positive spectrum and its lower edge at least $m$. The comparison does not make arbitrary matrices physical. Initial vectors, projection bases and exact continuum values still require an appropriate identification. This conclusion is conditional and does not give all of the field construction, comparison or validation required in the Millennium problem.

## Scope of the change

Revision 146 already has the conditional spectral endpoint, a finite row test and the full-sample comparison. This client changes the transfer threshold, the admissible degree and the finite measurements used to reach that endpoint. It supplies no estimates for the specific tuned family in the open same-action problem I.34.

