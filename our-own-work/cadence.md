# Four readings change the winning lag

[Review 18](README.md) · [CLEF v1.0](https://doi.org/10.5281/zenodo.21193511) · [Lean proof](proofs/Cadence.lean) · [How to replay](VERIFY.md)

**Corrected in [CLEF v1.0.1](https://doi.org/10.5281/zenodo.25728810), §4.6, pp. 9–10.** The revised equation includes both ends of the sum. The example below compares the two scores.

**In v1.0, equation (52) divides by one fewer than the number of terms.** Its weight depends on the lag. The error can change which period wins under equations (53) and (54).

Take the four readings $0, 1/5, 0, 1$ at indices $0,1,2,3$. Use absolute distance, tolerance 1 and the candidate lags $\{1,2\}$. For lag 1 the distances are $1/5,1/5,1$. For lag 2 they are $0,4/5$.

| Quantity | Lag 1 | Lag 2 | Higher coherence |
|---|---:|---:|---|
| Sum of distances | $7/5$ | $4/5$ | |
| Printed “average” | $7/10$ | $4/5$ | |
| Printed score | $3/10$ | $1/5$ | **Lag 1** |
| Actual average | $7/15$ | $2/5$ | |
| Corrected score | $8/15$ | $3/5$ | **Lag 2** |

Clipping is inactive throughout. The winning lag here means the larger of two scores. It carries no claim of irreducibility or a physical period.

## Repair

For $n+1$ samples indexed from 0 through $n$ and $1\le p\le n$, use

$$
d_p=\frac{1}{n+1-p}\sum_{i=0}^{n-p} d(S_L(t_i),S_L(t_{i+p})).
$$

Alternatively, with $N$ the **number of samples**, use $N-p$ in the denominator and $N-p-1$ as the final index. Declare the lag set before comparing scores. At $p=n$ there is one pair and its distance is the entire average. The printed denominator is zero there. A protocol may exclude that lag for lack of support, provided it says so.

For $p<n$ the printed value is the mean multiplied by $(n+1-p)/(n-p)$. That factor grows with the lag. The six Lean checks prove the admissible index set, pair count, factor, last-lag formula, exact example and reversal. None relies on assigning a meaning to division by zero.

## Source and scope

The sum and denominator in equation (52) on page 9 agree with line 432 of the archived TeX. An AI-assisted drafting step introduced the wrong count. We verified the mismatch against the public edition before checking its effect on the score.

## Nearby guards

- At equation (53) require a positive tolerance or specify a separate exact-match test. If no return qualifies at (50), record that outcome instead of taking a minimum of the empty set. An empty lag set similarly needs an explicit outcome for (54).
- The band-power bound at (57) uses a common frequency domain. If the denominator integrates over a strict measurement window, intersect the numerator band with that window. Otherwise a unit density on $[0,2]$ integrated over the full band but normalized only on $[0,1]$ gives 2. The table’s “total power” description supplies the intended interpretation. State it in the symbols.
- The creation-cost definition uses a positive part, so two equal ledger values can give zero cost. Report the gain and cost separately if the denominator vanishes. Apply the same domain check to a zero prediction baseline or a constant signal in autocorrelation. A local cost reading and a physical inference have separate requirements.

## Unresolved

Recompute any score table or selected lag that used the printed divisor. I did not establish that a deployed implementation or a later empirical result used it. No original file was changed.
