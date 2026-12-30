From Stdlib Require Import Reals Lra Lia.
Require Import Ratios.
Open Scope R_scope.

Theorem erase_floor (x y:nat->nat->R) (K H:R) (kp:0<K) (hp:0<H)
    (links:forall n t, x n t<=K*y n t /\ y n t<=H*x n t) :
    HasFloor x <-> HasFloor y.
Proof.
  apply (floor_iff _ _ _ _ kp hp). intros n t. destruct (links n t) as [a b].
  split;[|exact b]. apply (Rmult_le_reg_r K _ _ kp).
  replace (x n t/K*K) with (x n t) by (field;lra). nra.
Qed.

Theorem by_erasure (x y z:nat->nat->R) (K H L R0:R)
    (kp:0<K) (hp:0<H) (lp:0<L) (rp:0<R0)
    (links:forall n t,x n t<=K*y n t /\ y n t<=H*x n t)
    (prices:forall n t, y n t/L<=z n t /\ z n t<=R0*y n t) :
    HasFloor x <-> HasFloor z.
Proof.
  rewrite (erase_floor x y K H kp hp links).
  exact (floor_iff y z L R0 lp rp prices).
Qed.

Fixpoint subtotal (s:nat->R) (n:nat) : R :=
  match n with O=>0 | S k=>subtotal s k + s k end.

Theorem blind_count (m:nat) (s:nat->R) (D t:R)
    (bounds:forall i,(i<m)%nat -> t^2*s i<=D) :
    t^2 * subtotal s m <= INR m*D.
Proof.
  induction m as [|k ih].
  - cbn [subtotal INR]. nra.
  - specialize (ih (fun i hi=>bounds i (Nat.lt_trans _ _ _ hi (Nat.lt_succ_diag_r k)))).
    specialize (bounds k (Nat.lt_succ_diag_r k)).
    cbn [subtotal]. rewrite S_INR. nra.
Qed.
Print Assumptions erase_floor.
Print Assumptions by_erasure.
Print Assumptions blind_count.
