From Stdlib Require Import Reals Lra Lia.
Require Import Ratios Bridge.
Open Scope R_scope.

Theorem row_bill (s c q j t rho:R) (hr:0<rho)
    (bound:q<=rho*s) (pay:forall k:R, 2*k*c-k^2*q<=j)
    (ht:0<=t) (good:t*s<=Rabs c) : t^2*s<=rho*j.
Proof.
  apply (strong_row _ _ _ _ ht good). intro k.
  pose proof (pay (k/rho)) as d.
  apply (Rmult_le_compat_l rho _ _ (Rlt_le _ _ hr)) in d.
  eapply Rle_trans; [|exact d].
  apply (Rmult_le_reg_l rho _ _ hr).
  replace (rho*(rho*(2*(k/rho)*c-(k/rho)^2*q))) with
    (rho*2*k*c-k^2*q) by (field;lra).
  pose proof (Rmult_le_compat_l (k^2) _ _ ltac:(nra) bound). nra.
Qed.

Theorem summed (s c q j:nat->R) (n:nat) (rho t:R) (hr:0<rho) (ht:0<=t)
    (inputs:forall i,(i<n)%nat -> q i<=rho*s i /\
      (forall k:R, 2*k*c i-k^2*q i<=j i) /\ t*s i<=Rabs (c i)) :
    t^2 * subtotal s n <= rho*subtotal j n.
Proof.
  induction n as [|k ih].
  - cbn [subtotal]. nra.
  - specialize (ih (fun i hi=>inputs i (Nat.lt_trans _ _ _ hi (Nat.lt_succ_diag_r k)))).
    destruct (inputs k (Nat.lt_succ_diag_r k)) as [b [p g]].
    pose proof (row_bill _ _ _ _ _ _ hr b p ht g).
    cbn [subtotal]. nra.
Qed.

Theorem reaches (a E rho J M t d:R) (hr:0<rho)
    (paid:t^2*M<=rho*J) (needed:d*a*E*rho<=t^2*M) :
    d*a*E<=J.
Proof. apply (Rmult_le_reg_l _ _ _ hr). nra. Qed.

Print Assumptions row_bill.
Print Assumptions summed.
Print Assumptions reaches.
