From Stdlib Require Import Reals Lra.
Open Scope R_scope.

Theorem local_floor (t a E Q W J:R) (ht:0<t) (ha:0<a) (he:0<E)
    (size:a*E <= Q) (paid:t^2*W<=J) (eps:R)
    (hz:0<eps) (low:J<eps*t^2*a*E) : W/Q<eps.
Proof.
  assert (qp:0<Q) by nra.
  apply (Rmult_lt_reg_r Q _ _ qp).
  replace (W/Q*Q) with W by (field;lra).
  apply (Rmult_lt_reg_l (t^2) _ _ ltac:(nra)).
  assert (p:0<eps*t^2) by (apply Rmult_lt_0_compat;nra).
  pose proof (Rmult_le_compat_l _ _ _ (Rlt_le _ _ p) size). nra.
Qed.

Definition Quiet (J E : nat -> nat -> R) :=
  forall u:R, 0<u -> exists n0:nat, forall n:nat, (n0<=n)%nat ->
    forall k:nat, J n k < u*E n k.

Theorem vanishing_share (t a:R) (ht:0<t) (ha:0<a)
    (E Q W J:nat -> nat -> R) (he:forall n k, 0<E n k)
    (size:forall n k, a*E n k <= Q n k)
    (paid:forall n k, t^2*W n k <= J n k)
    (silent:Quiet J E) :
    forall eps:R, 0<eps -> exists n0:nat, forall n:nat, (n0<=n)%nat ->
      forall k:nat, W n k / Q n k < eps.
Proof.
  intros eps hz.
  assert (p:0<eps*t^2*a) by (repeat apply Rmult_lt_0_compat; nra).
  destruct (silent _ p) as [n0 h]. exists n0.
  intros n hn k.
  exact (local_floor _ _ _ _ _ _ ht ha (he n k) (size n k) (paid n k) eps hz (h n hn k)).
Qed.
Print Assumptions local_floor.
Print Assumptions vanishing_share.
