From Stdlib Require Import Reals Lra Lia.
Open Scope R_scope.

Definition Pays (rho s c j:R) :=
  forall k:R, 2*k*c-k^2*rho*s <= j.

Theorem row_square (rho s c j:R) (hr:0<rho) (hs:0<=s) (pay:Pays rho s c j) :
    c^2 <= rho*s*j.
Proof.
  destruct (Req_dec s 0) as [e|e].
  - subst s. destruct (Req_dec c 0) as [h|h].
    + subst c. nra.
    + specialize (pay ((j+1)/(2*c))).
      replace (2*((j+1)/(2*c))*c) with (j+1) in pay by (field; lra). nra.
  - assert (p:0<rho*s) by nra.
    specialize (pay (c/(rho*s))).
    apply (Rmult_le_compat_r (rho*s) _ _ (Rlt_le _ _ p)) in pay.
    replace ((2*(c/(rho*s))*c-(c/(rho*s))^2*rho*s)*(rho*s)) with
       (c^2) in pay by (field; nra). nra.
Qed.

Definition retained (t s c:R) := if Rle_dec (t*s) (Rabs c) then s else 0.

Theorem row_kept (rho s c j:R) (hr:0<rho) (hs:0<=s)
    (pay:Pays rho s c j) (t:R) (ht:0<=t) :
    t^2*retained t s c <= rho*j.
Proof.
  assert (nj:0<=j) by (specialize (pay 0); nra).
  unfold retained. destruct (Rle_dec (t*s) (Rabs c)) as [h|h].
  - destruct (Req_dec s 0) as [z|z]. subst s. nra.
    assert (a:(t*s)^2<=c^2).
    { pose proof (Rabs_pos c). unfold Rabs in *.
      destruct (Rcase_abs c).
      + pose proof (Rmult_le_compat_r (-c+t*s) _ _ ltac:(nra) h). nra.
      + pose proof (Rmult_le_compat_r (c+t*s) _ _ ltac:(nra) h). nra. }
    apply (Rmult_le_reg_r s _ _ ltac:(lra)).
    pose proof (row_square rho s c j hr hs pay). nra.
  - nra.
Qed.

Fixpoint addRows (f:nat->R) (n:nat) : R :=
 match n with O=>0 | S k=>addRows f k + f k end.

Theorem all_rows (rho t:R) (hr:0<rho) (ht:0<=t) (n:nat) (s c j:nat->R)
    (legal:forall i, (i<n)%nat -> 0<=s i /\ Pays rho (s i) (c i) (j i)) :
    t^2 * addRows (fun i=>retained t (s i) (c i)) n <= rho*addRows j n.
Proof.
  induction n as [|k ih].
  - cbn [addRows]. nra.
  - specialize (ih (fun i hi=>legal i (Nat.lt_trans _ _ _ hi (Nat.lt_succ_diag_r k)))).
    destruct (legal k (Nat.lt_succ_diag_r k)) as [hs hp].
    pose proof (row_kept _ _ _ _ hr hs hp _ ht).
    cbn [addRows]. nra.
Qed.

Theorem surviving_share (rho t d E S J:R) (hr:0<rho)
    (en:d*E<=S) (paid:t^2*S<=rho*J) : (t^2*d/rho)*E<=J.
Proof.
  apply (Rmult_le_reg_r rho _ _ hr).
  replace (t^2*d/rho*E*rho) with (t^2*d*E) by (field; lra).
  pose proof (Rmult_le_compat_l (t^2) _ _ ltac:(nra) en). nra.
Qed.

Theorem necessary (rho t a E S J:R) (hr:0<rho) (paid:t^2*S<=rho*J)
    (ht:0<t) (low:J<(t^2*a/rho)*E) : S<a*E.
Proof.
  destruct (Rlt_dec S (a*E)) as [h|h]. exact h.
  pose proof (surviving_share rho t a E S J hr ltac:(lra) paid). lra.
Qed.
Print Assumptions row_square.
Print Assumptions row_kept.
Print Assumptions all_rows.
Print Assumptions surviving_share.
Print Assumptions necessary.
