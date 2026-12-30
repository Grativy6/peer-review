From Stdlib Require Import Reals Lra Lia.
Require Import Reports Twin.
Open Scope R_scope.

Definition allowance (n t : nat) := 4*relative n t.

Lemma poly (n:nat) :
    (INR n ^ 2 + 7*INR n + 32)*(4/5)^n <= 32.
Proof.
  induction n as [|k ih].
  - cbn [INR pow]. lra.
  - rewrite S_INR.
    assert (h : ((INR k+1)^2 + 7*(INR k+1)+32)*(4/5) <= INR k ^2 + 7*INR k+32).
    { destruct k as [|k]. cbn [INR]. lra.
      rewrite S_INR. pose proof (pos_INR k). nra. }
    pose proof (Rmult_le_compat_r ((4/5)^k) _ _ (Rlt_le _ _ (positive_power (4/5) k ltac:(lra))) h) as m.
    rewrite Rmult_assoc in m. exact (Rle_trans _ _ _ m ih).
Qed.

Theorem geometric (n:nat) : (INR n + 1)^2 * (4/5)^n <= 32.
Proof.
  apply Rle_trans with ((INR n ^2 + 7*INR n+32)*(4/5)^n).
  - apply Rmult_le_compat_r.
    + apply Rlt_le, positive_power. lra.
    + pose proof (pos_INR n). nra.
  - apply poly.
Qed.

Theorem long_lived (n:nat) : 0 < 1-rate n /\ 1-rate n <= 16/(INR n+1)^2.
Proof.
  destruct (energy_strict n) as [l h].
  unfold rate. split. lra.
  pose proof (pos_INR n) as nn.
  assert (p : 0 < (INR n+1)^2) by nra.
  apply (Rmult_le_reg_r ((INR n+1)^2) _ _ p).
  replace (16/(INR n+1)^2 * (INR n+1)^2) with 16 by (field; lra).
  pose proof (Rmult_le_compat_r _ _ _ (Rlt_le _ _ p) l).
  pose proof (geometric n). nra.
Qed.

Theorem plenty (n:nat) (hn:(7<=n)%nat) : 1/2 <= energy n.
Proof.
  assert (nn : 7 <= INR n).
  { replace 7 with (INR 7) by (simpl; lra). now apply le_INR. }
  assert (p : 64 <= (INR n+1)^2) by nra.
  pose proof (Rmult_le_compat_r _ _ _ (Rlt_le _ _ (positive_power (4/5) n ltac:(lra))) p).
  pose proof (geometric n). destruct (energy_strict n). nra.
Qed.

Theorem all_delays (n t:nat) (hn:(7<=n)%nat) : allowance n t <= 4096/(INR n+1).
Proof.
  pose proof (energy_live n ltac:(lia)) as p.
  pose proof (pos_INR n) as nn.
  unfold allowance. rewrite same_delay by lia.
  apply (Rmult_le_reg_r (energy n*(INR n+1)) _ _ ltac:(nra)).
  replace (4*(budget n/energy n)*(energy n*(INR n+1))) with
      (4*budget n*(INR n+1)) by (field; lra).
  replace (4096/(INR n+1)*(energy n*(INR n+1))) with (4096*energy n) by (field; lra).
  pose proof (Rmult_le_compat_r (INR n+1) _ _ ltac:(lra) (budget_upper n)).
  assert (q : INR n*(INR n+1) <= (INR n+1)^2) by nra.
  pose proof (Rmult_le_compat_r _ _ _ (Rlt_le _ _ (positive_power (4/5) n ltac:(lra))) q).
  pose proof (geometric n). pose proof (plenty n hn). nra.
Qed.

Theorem forever (eps:R) (he:0<eps) :
  exists N:nat, forall n:nat, (N<=n)%nat ->
    1-eps < rate n /\ rate n < 1 /\ forall t:nat, allowance n t < eps.
Proof.
  destruct (archimed_cor1 (eps/4096) ltac:(lra)) as [k [inv hk]].
  assert (pk : 0 < INR k) by (apply lt_0_INR; exact hk).
  pose proof (Rmult_lt_compat_r (INR k) _ _ pk inv) as cross.
  rewrite Rinv_l in cross by lra.
  assert (hi : 4096/eps < INR k).
  { apply (Rmult_lt_reg_r eps _ _ he).
    replace (4096/eps*eps) with 4096 by (field; lra). nra. }
  exists (Nat.max 7 k).
  intros n hn.
  pose proof (le_INR k n ltac:(lia)) as kn.
  pose proof (pos_INR n) as nn.
  assert (b : 4096/(INR n+1)<eps).
  { apply (Rmult_lt_reg_r (INR n+1) _ _ ltac:(lra)).
    replace (4096/(INR n+1)*(INR n+1)) with 4096 by (field; lra).
    assert (e : 4096/eps < INR n+1) by lra.
    apply (Rmult_lt_compat_r eps _ _ he) in e.
    replace (4096/eps*eps) with 4096 in e by (field; lra). nra. }
  assert (c : 16/(INR n+1)^2 <= 4096/(INR n+1)).
  { apply (Rmult_le_reg_r ((INR n+1)^2) _ _ ltac:(nra)).
    replace (16/(INR n+1)^2*(INR n+1)^2) with 16 by (field; lra).
    replace (4096/(INR n+1)*(INR n+1)^2) with (4096*(INR n+1)) by (field; lra).
    nra. }
  destruct (long_lived n) as [lo cap].
  split; [lra|]. split; [lra|].
  intro t. exact (Rle_lt_trans _ _ _ (all_delays n t ltac:(lia)) b).
Qed.

Print Assumptions geometric.
Print Assumptions long_lived.
Print Assumptions plenty.
Print Assumptions all_delays.
Print Assumptions forever.
