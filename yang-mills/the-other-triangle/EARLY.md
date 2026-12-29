# What survived the first drafts?

[Chris Pang](https://orcid.org/0009-0001-5549-6889) with Hearthline · 29 December 2026 · [The Other Triangle](README.md) · [Proof](PROOF.md)

In May, Pang asked how much of an earlier distinction a later observer could still recover. In December, a version of that question turned up in a calculation on two neighboring Wilson slices. Here is where the resemblance becomes an identity, and where it stops.

## An observer in the middle

In [*Shadow Lattice and Dispersal Lattice*](https://zenodo.org/records/20450735) (29 May, §§7–8, pp. 5–7), a proposed dispersal model has loss rate

$$
E(t)=\frac{\Lambda(t)D(t)}{1+\alpha B(t)}.
$$

In the [new calculation](PROOF.md#2-insert-a-gaussian-point), take a centered real signal $f(X)$ of variance $N$ and let the observer see only the auxiliary Gaussian midpoint $Z$. At that midpoint $X$ and $Y$ are conditionally independent with the same conditional law. The one-step return is therefore

$$
r=\mathbb E[f(X)f(Y)]
 =\mathbb E\!\left[\mathbb E(f(X)\mid Z)^2\right].
$$

So $r$ is exactly the variance recovered by the best mean-square predictor from that record. The rest is the prediction error. Under the [pair inequality](PROOF.md#4-pay-once),

$$
\mathbb E\,\operatorname{Var}(f(X)\mid Z)
=N-r\ \ge\ \frac{N}{1+\beta C}.
$$

The denominator has the same form. The May expression models a continuous rate and includes a separate repair term in the evolution of $D$. The December result bounds a loss over one step. Here $\beta$ is the Wilson coupling and $C$ is the cost of a specific symmetric probe. The midpoint is a mathematical observation introduced in the proof.

Why insist on a **common** rate? Even with no repair, $\Lambda=1$ and $\alpha B(t)=t$, the May model gives $D(t)=D(0)/(1+t)$. It loses distinction at every finite time while decaying more slowly than every positive exponential.

## Three cautions that still help

- [*Entropy and Recoverable Distinction*](https://zenodo.org/records/20484993) (1 June, §§5 and 11). Specify what the observer can recover. Here the score uses squared error. It is neither Shannon entropy nor a claim about thermodynamic entropy.
- [*MEGA*](https://zenodo.org/records/20453254) (30 May, §§2–4). Adjacency alone leaves the scale unspecified. One lattice tick lasts $a$ physical time units, so the same return fraction $q$ gives rate $-\log(q)/a$.
- [*PAL/PERSIST AI Ethics*](https://zenodo.org/records/20450866) (May, p. 12). The early warning about metric substitution also makes a useful audit question. Which proposition did the checker verify? In this work, identifying the matched continuum quantities and proving the weak-coupling estimate remain separate [mathematical obligations](WILSON.md).

This retrospective comparison was made after the proof clients were written. The four papers document the earlier questions. The [52 Lean reports](VERIFY.md) belong to the present study.
