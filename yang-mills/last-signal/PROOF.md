# Why a late challenger can speak for everyone

[Overview](README.md) · [Wilson calculation](WILSON.md) · [Experiment](https://grativy6.github.io/peer-review/yang-mills/last-signal/explore.html)

## 1. Test the winner after choosing it

For a label $j$ let $F_j(t)=\operatorname{Re}\langle x_j,e^{-tD}x_j\rangle$. The score is

$$
f_j(n)=\frac{F_j(2n+2)}{1+F_j(2)}.
$$

Time zero never enters. The denominator keeps the initial score at most one even if the normalization of a field varies between labels. For each label the scores are nonnegative, decreasing in the weak sense, and log-convex,

$$
f(n+1)^2\le f(n) f(n+2).
$$

Indeed the numerator is $\|(e^{-D})^{n+1} x_j\|^2$. Apply Cauchy–Schwarz to the adjacent powers on either side of the middle one. The implementation also handles zero readings. [Cooling](Cooling.lean)

Start with label zero. At round $n+1$ compare the incumbent and the first coordinate of Lean's `Nat.unpair n`, both evaluated at $n+1$. Replace only on strict improvement. Every label returns infinitely often. Denote the chosen label by $w_n$. Test

$$
f_{w_n}(n+1) \le q f_{w_n}(n),\qquad q=e^{-2m}.
$$

The next measurement judges the already selected signal. Comparing two different winners across the two times would change the question. [Schedule and controls](TwoAtATime.lean)

## 2. Why the rule works

If a label ever violates the cap $q$, one of its positive consecutive ratios is strictly greater than $q$. Log-convexity forces that same label above $c t^n$ eventually for some $t>q$ and $c>0$. Choose $q<p<t$. At a sufficiently late visit the challenger exceeds $p^n$, so the winner does too.

If a score exceeds $p^n$ then its next ratio exceeds $p$. A ratio at most $p$ would force all previous steps below the same cap and hence the score at most $p^n$. Now the winner can only be replaced by a stronger challenger. By induction the threshold is exceeded forever. **One violation anywhere forces failure at every sufficiently late round.** [Persistence](Persistence.lean) · [No escape](NoEscape.lean)

### If a comparison is uncertain

The proof permits a fixed factor $K\ge1$ in how well the new winner must match the challenger. Its score must cover the incumbent up to additive error $e_n$ and must cover the challenger up to $K$ times the winning score plus $e_n$. A fixed multiplicative loss on the incumbent at every step is outside this guarantee.

With verified intervals $s\le f\le B s$, switch only if the challenger's lower bound exceeds the incumbent's upper bound. This supplies $K=B^2$ and no additive loss. With absolute error $\epsilon_n$ in each score, comparing the displayed values supplies $K=1$ and $e_n=2\epsilon_n$.

For a fixed $q>0$, both the allowed comparison loss and the nonnegative final slack may be any sequences eventually bounded by $r^n$ for every $r>q$. This includes constant multiples of $q^n$. Use $q<r<p<t$ and the stronger threshold

$$
p^n+\frac r{p-r}r^n.
$$

One sufficiently late visit crosses it even with the factor $K$. Multiplying the threshold by $p$ and paying $r^{n+1}$ leaves exactly the next threshold. The remaining margin $(p-q)p^n$ eventually pays the final slack. A fixed absolute noise floor generally fails this assumption.

## 3. A sharp number

Let $b$ be the supremum of all the consecutive ratios on all listed signals. Use zero for a silent ratio $0/0$. Every winner's ratio is at most $b$. Each positive bound strictly below $b$ is eventually violated forever. Consequently

$$
\frac{f_{w_n}(n+1)}{f_{w_n}(n)}\longrightarrow b,
\qquad
\text{relative separation}\longrightarrow 2(1-b).
$$

[SharpReading](SharpReading.lean) proves the limit for exact decisions and for selectors meeting the comparison condition at every positive base. No single winner or isolated eigenvalue is required.

For each listed vector the cap $q$ gives an exponential diagonal estimate at the unbounded sample times $2,4,\ldots$, allowing an individual prefactor. The authors' `norm_le_of_sampled_diagonal` gives sharp decay at every nonnegative real time. Their `span_decay` and `vacuum_complement_core` then pass to the closed linear span and identify the kernel. We use a unit vacuum in the kernel, totality in its orthogonal complement and at least one nonzero vector. The converse follows by applying centered decay to every heated vector. Thus the spectral conclusion holds at $m>0$ exactly when $b\le e^{-2m}$. [WholeFamily](WholeFamily.lean)

For context, the large-time diagonal exponent of a fixed vector is classical. See [Keller, Lenz, Vogt and Wojciechowski, Theorem 1.1(b)](https://arxiv.org/pdf/1101.0373#page=3). The question here concerns a changing winner, the next reading and the quantifiers across cutoffs. We make no priority claim.

## 4. An arbitrarily long false sense of security

In a pair of modes take the scores

$$
f_r(n)=\frac{r^n+(1-r)^n}{4},\qquad \tfrac12\le r<1.
$$

The opening scores are always $1/2,1/4$. The sharp retention cap for that label is $r$. The solid family uses $3/4$ everywhere. In the other family the pair $2j,2j+1$ has the same value for $j<d$, then $r=1-1/(j+5)$. Its supremum is one. The first new challenger $2d$ appears at round $2d(2d+1)+1$ for $d>0$. All earlier challenger and leader histories agree. [SameOpening](SameOpening.lean) checks the infinite scalar statements and arbitrary finite agreement. The opening separation of each listed signal is exactly one. The common floors are $1/2$ and zero.

A Hilbert-space realization explains why checking the listed generators only at their opening can miss a linear combination. In block $j$ put eigenvalues $r,1-r$ on $e^{-2D}$. Take the two vectors whose images under $e^{-D}$ are $(1,\pm1)/\sqrt2$ on that block. They span it and have $F(2)=1$. Adding them isolates the slow channel. Every preimage exists since the block is finite and both eigenvalues are positive. Take the orthogonal sum and adjoin a vacuum. This realization is a hand argument. Lean checks the score model separately.

## Unresolved

The finite example establishes a limit on finite inference in this model. It supplies no candidate physical SU(2) counterexample. The next proof uses the Wilson family itself and spells out what a successful measurement would require.

