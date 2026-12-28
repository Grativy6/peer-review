# How soon is half?

[Review 18](README.md) · [Play with the three readings](https://grativy6.github.io/peer-review/our-own-work/threshold.html) · [BRRRT v2.0](https://doi.org/10.5281/zenodo.22261831) · [Lean proof](proofs/Bracket.lean) · [How to replay](VERIFY.md)

**Corrected in [BRRRT v2.0.1](https://doi.org/10.5281/zenodo.25728817), §§5.1–5.3, pp. 8–9.** The sharp general bracket for the onset is closed at both ends. This matters even for a positive, strictly decreasing measurement with an unambiguous identity, a perfect clock and zero measurement error.

Start at time zero. Observe 4 at time 0, 3 at time 1, and 1½ at time 2. Half the baseline is 2. The first qualifying **sample** is at 2. What is the earliest **model time**?

## One family settles the entire interval

For each $c\in[1,2]$ define a model on $[0,2]$ by

$$
m_c(t)=
\begin{cases}
2-(t-1)/2 & \text{if }1<t\text{ and }c\le t,\\
4-t & \text{otherwise.}
\end{cases}
$$

Each branch strictly decreases. The transition always jumps downward. Each model has the same three readings. The set $H_c$ of times at or below 2 is

- $(1,2]$ when $c=1$,
- $[c,2]$ when $1<c\le 2$.

In every case $\inf H_c=c$. Thus no proper subset of the closed interval covers every possible model onset. At $c=1$, $m_c(1)=3$. There is no first qualifying real time, although the infimum exists. For the discrete domain $\{0,1,2\}$ the same functions all give a first hit at 2.

This is the exact point where the prose and the definition part ways. BRRRT v2.0 defines a crossing by an infimum in §5.1, describes an earliest point in §5.2, then excludes the lower endpoint in §5.3. The continuity witness in §4 concerns the identity and comparability of the measurand. It does not impose right continuity on its numerical trajectory.

## A repair that keeps both uses

Let $a=t_k-t_0$, $u=t_{k+1}-t_0$ and let $b$ denote the threshold. For a nonincreasing reading on the declared elapsed-time domain, with $m(a)>b$ and $m(u)\le b$, each qualifying time is strictly after $a$. Therefore $a$ is a lower bound and $u$ is a qualifying time. The infimum obeys $a\le T\le u$.

The strict lower bound $a<T$ holds **exactly when** some positive interval immediately after $a$ contains no qualifying domain time. If $T>a$, take the interval up to $T$. Conversely such a gap gives a strictly larger lower bound. Right continuity at $a$ within the time domain suffices, as does an attained infimum. These conditions need not be imposed simultaneously.

> **Suggested text.** Report the infimum of the qualifying times as the modeled onset. Say whether it is attained. Call a time the first qualifying observation only when it belongs to the observed set and is least there. Under monotonicity alone use $[t_k-t_0,t_{k+1}-t_0]$. The left endpoint may be excluded when a positive right gap is justified, for example by right continuity at the preceding observation or by attainment. Keep the existing rule for no crossing observed in scope.

A further test should separate **strict bracketing** from **attainment**. Keep the upper branch $4-t$ through $t=1.5$ inclusive and use $2-(t-1)/2$ afterwards. The infimum 1.5 is strictly inside the bracket but still unattained. Right continuity only at the preceding sample does not guarantee attainment at the crossing.

## Evidence and reach

[Bracket.lean](proofs/Bracket.lean) proves the closed bracket, exact gap criterion, right-continuity and attainment implications, the entire family of strictly decreasing functions and the discrete sample control. Positive rescaling preserves the threshold set and its attainment status.

The printed location is page 9. The packaged Markdown source gives the definition at lines 254–278 and the bracket at lines 295–309. In §4 the witness maintains the identity or comparability of the quantity. This supplies no right continuity of its numerical trajectory.

## Unresolved

A particular application must still specify its time domain, observation uncertainty, measurement rule and purpose. This review establishes no mechanism, permission, host reliability or conformance status.
