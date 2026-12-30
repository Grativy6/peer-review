From Stdlib Require Import Reals Lra.
Open Scope R_scope.

Theorem sharp_row (s c D:R) (hit:c=s)
  (test:forall k:R, 2*k*c-k^2*s<=D) : s<=D.
Proof. specialize (test 1). nra. Qed.

Theorem strong_row (s c D t:R) (t0:0<=t) (hit:t*s<=Rabs c)
  (test:forall k:R, 2*k*c-k^2*s<=D) : t^2*s<=D.
Proof.
  apply (Rmult_le_compat_l t _ _ t0) in hit.
  unfold Rabs in hit. destruct (Rcase_abs c).
  - specialize (test (-t)). nra.
  - specialize (test t). nra.
Qed.

Theorem two_sided (M D S K H:R) (mp:0<M) (dp:0<=D) (sp:0<S)
    (kp:0<K) (hp:0<H) (low:M<=K*S) (high:S<=H*M) :
    (D/M)/H<=D/S /\ D/S<=K*(D/M).
Proof.
  split.
  - apply (Rmult_le_reg_r (M*H*S) _ _ ltac:(repeat apply Rmult_lt_0_compat;assumption)).
    replace (D/M/H*(M*H*S)) with (D*S) by (field;lra).
    replace (D/S*(M*H*S)) with (D*(H*M)) by (field;lra).
    apply Rmult_le_compat_l; assumption.
  - apply (Rmult_le_reg_r (M*S) _ _ ltac:(nra)).
    replace (D/S*(M*S)) with (D*M) by (field;lra).
    replace (K*(D/M)*(M*S)) with (D*(K*S)) by (field;lra).
    apply Rmult_le_compat_l; assumption.
Qed.

Theorem price_share (D S q Q L R0:R) (dp:0<=D) (sp:0<S) (qp:0<=q) (Qp:0<Q)
    (lp:0<L) (rp:0<R0)
    (a:D<=L*q) (b:q<=R0*D) (c:S<=L*Q) (d:Q<=R0*S) :
    (D/S)/(L*R0) <= q/Q /\ q/Q <= L*R0*(D/S).
Proof.
  split.
  - apply (Rmult_le_reg_r (S*(L*R0)*Q) _ _ ltac:(repeat apply Rmult_lt_0_compat;assumption)).
    replace (D/S/(L*R0)*(S*(L*R0)*Q)) with (D*Q) by (field;lra).
    replace (q/Q*(S*(L*R0)*Q)) with (L*q*(R0*S)) by (field;lra).
    pose proof (Rmult_le_compat_l _ _ _ dp d).
    pose proof (Rmult_le_compat_r (R0*S) _ _ ltac:(nra) a). nra.
  - apply (Rmult_le_reg_r (S*Q) _ _ ltac:(nra)).
    replace (q/Q*(S*Q)) with (q*S) by (field;lra).
    replace (L*R0*(D/S)*(S*Q)) with (R0*D*(L*Q)) by (field;lra).
    pose proof (Rmult_le_compat_l _ _ _ qp c).
    pose proof (Rmult_le_compat_r (L*Q) _ _ ltac:(nra) b). nra.
Qed.

Definition HasFloor (f:nat->nat->R) :=
  exists b:R, 0<b /\ exists n0:nat, forall n:nat, (n0<=n)%nat -> forall t, b <= f n t.

Theorem floor_iff (x y:nat->nat->R) (L R0:R) (lp:0<L) (rp:0<R0)
    (bounds:forall n t,x n t/L <= y n t /\ y n t <= R0*x n t) :
    HasFloor x <-> HasFloor y.
Proof.
  split; intros [b [bp [n0 h]]].
  - exists (b/L). split.
    + unfold Rdiv. apply Rmult_lt_0_compat. exact bp. now apply Rinv_0_lt_compat.
    + exists n0. intros n hn t. apply Rle_trans with (x n t/L).
      * unfold Rdiv. apply Rmult_le_compat_r. left. now apply Rinv_0_lt_compat.
        exact (h n hn t).
      * exact (proj1 (bounds n t)).
  - exists (b/R0). split.
    + unfold Rdiv. apply Rmult_lt_0_compat. exact bp. now apply Rinv_0_lt_compat.
    + exists n0. intros n hn t. apply (Rmult_le_reg_r R0 _ _ rp).
      replace (b/R0*R0) with b by (field;lra).
      specialize (h n hn t). destruct (bounds n t). nra.
Qed.

Print Assumptions sharp_row.
Print Assumptions strong_row.
Print Assumptions two_sided.
Print Assumptions price_share.
Print Assumptions floor_iff.
