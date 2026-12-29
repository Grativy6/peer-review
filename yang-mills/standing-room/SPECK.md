# One speck and two different questions

[Experiment](https://grativy6.github.io/peer-review/yang-mills/standing-room/explore.html) · [Main proof](PROOF.md) · [Exact Lean statements](TwoOrders.lean)

## Which comes first?

The common-rate question fixes a single rate, then fixes a round. Cutoff thresholds can depend on that round. In the stronger fixed-lattice question, the cutoffs have to work simultaneously for every future round. These orders expose different kinds of evidence.

Let $\omega_i$ be the unit lattice vacuum, $T_i\omega_i=\omega_i$. If the original input $z_i$ is perpendicular to $\omega_i$, write $z'_i=z_i+\alpha_i\omega_i$. For every integer $k\ge0$,

$$
\operatorname{Re}\langle z'_i,T_i^k z'_i\rangle
=\operatorname{Re}\langle z_i,T_i^k z_i\rangle+|\alpha_i|^2.
$$

Change only label zero by choosing $\alpha_i=a_i$, the mesh. Its norm change is $a_i$. All its fixed-time limits are unchanged. Under the shared matching hypotheses, [split_orders](TwoOrders.lean#L59) proves the existence of a common limiting rate is unchanged too, whether true or false.

Now freeze a single lattice. The extra return never decays. For any label with any nonzero vacuum overlap, its scores have a strictly positive floor. They cannot satisfy an exponential upper cap strictly below one forever. Since the challenger returns, [the contest theorem](https://github.com/Grativy6/peer-review/tree/526c85b87307d688a2ca80aaac8bc7a820436ec5/yang-mills/last-signal/NoEscape.lean) forces all sufficiently late winners to fail any proposed positive rate. This conclusion works for the actual Wilson transfer even when other labels change leaders. [OneSpeck](OneSpeck.lean)

The alteration violates exact finite-cutoff centering. [Shabir, Gunara and Faizal, equation U.249](https://arxiv.org/pdf/2612.30552v1#page=526) center the cutoff vectors explicitly. The example shows why omitting that operation matters. It leaves the exactly centered physical question open. The comparison is conditional on a supplied matched family and does not construct a physically gapped family.

## The repair

For an arbitrary signal $v$ the single number $|\langle\omega_i,v\rangle|^2$ suffices to correct all its diagonal returns. Subtract it from each raw return **before** forming scores or ratios. This gives precisely the returns of $v-\langle\omega_i,v\rangle\omega_i$. Apply it to every affected label and recompute the choices. A squared magnitude alone need not identify the phase needed to reconstruct the original vector. [Lean proof](Subtract.lean#L43)

## Why seventeen?

In this control the raw return at round $n$ is $C_d(n)=2^{-n}+4^{-d}$. The active channel halves every block, the other channel stays fixed. The test asks whether the next reading retains at most $3/4$.

$$
C_d(n+1)-\tfrac34 C_d(n)=\tfrac14(4^{-d}-2^{-n}).
$$

Hence the last pass is $n=2d$, with equality. At $n=2d+1$ the retained fraction is exactly $5/6$. The dial starts at $d=8$ for the seventeenth-round example. [All depths and this control in Lean](Seventeen.lean)

The control uses round numbers starting at zero and a block-ratio test. The numerical threshold and depth are illustrative. The result about a persistent component on the Wilson family is a separate theorem.
