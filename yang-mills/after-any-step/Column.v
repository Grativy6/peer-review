From Stdlib Require Import Reals Lra Arith.PeanoNat.
Require Import Room.
Open Scope R_scope.

Fixpoint subtotal (f : nat -> R) (n : nat) : R :=
  match n with
  | O => 0
  | S k => subtotal f k + f k
  end.

Theorem telescope (r s : nat -> R) (K : R) (n : nat)
    (step : forall j, (j < n)%nat -> r j <= r (S j) + K*s j) :
    r O <= r n + K * subtotal s n.
Proof.
  induction n as [|k ih].
  - simpl. lra.
  - specialize (ih (fun j hj => step j (Nat.lt_trans _ _ _ hj (Nat.lt_succ_diag_r k)))).
    pose proof (step k (Nat.lt_succ_diag_r k)).
    cbn [subtotal]. nra.
Qed.

Theorem credits (c s y : nat -> R) (rho a : R) (n : nat)
    (row : forall j, (j < n)%nat -> 2*a*c j - a^2*rho*s j <= y j) :
    2*a*subtotal c n - a^2*rho*subtotal s n <= subtotal y n.
Proof.
  induction n as [|k ih].
  - cbn [subtotal]. nra.
  - specialize (ih (fun j hj => row j (Nat.lt_trans _ _ _ hj (Nat.lt_succ_diag_r k)))).
    pose proof (row k (Nat.lt_succ_diag_r k)).
    cbn [subtotal]. nra.
Qed.

Theorem every_box (rho K t : R) (hr : 1 <= rho) (hk : 0 < K) (ht : 0 <= t)
    (n : nat) (r s c y : nat -> R) (start : 0 <= r O) (last : r n = 0)
    (step : forall j, (j < n)%nat -> r j <= r (S j) + K*s j)
    (row : forall j, (j < n)%nat -> 2*(t/rho)*c j - (t/rho)^2*rho*s j <= y j)
    (align : t * subtotal s n <= subtotal c n) :
    t^2/rho * (1/K) * r O <= subtotal y n.
Proof.
  pose proof (telescope r s K n step) as low.
  rewrite last in low.
  apply (volume_comparison rho (1/K) (r O) (subtotal s n) (subtotal c n) t
           (rho * subtotal s n) (subtotal y n)).
  - exact hr.
  - unfold Rdiv. rewrite Rmult_1_l. now apply Rinv_0_lt_compat.
  - exact start.
  - apply (Rmult_le_reg_l K _ _ hk).
    replace (K * (1/K * r O)) with (r O) by (field; lra).
    lra.
  - exact align.
  - exact ht.
  - apply Rle_refl.
  - pose proof (credits c s y rho (t/rho) n row). nra.
Qed.

Print Assumptions telescope.
Print Assumptions credits.
Print Assumptions every_box.
