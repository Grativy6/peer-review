From Stdlib Require Import Reals Lra Lia.
Require Import Rows.
Open Scope R_scope.

Theorem match_row (w x y:R) : w*(x-y)*(x-y)=w*(x-y)^2.
Proof. ring. Qed.

Theorem first_paid (rho s c j:R) (hr:0<rho) (hs:0<s) (clear:c=s)
    (pay:Pays rho s c j) : 0<s/rho /\ s/rho<=j.
Proof.
  pose proof (row_square _ _ _ _ hr (Rlt_le _ _ hs) pay) as b.
  rewrite clear in b.
  split.
  - unfold Rdiv. apply Rmult_lt_0_compat. exact hs. apply Rinv_0_lt_compat. exact hr.
  - apply (Rmult_le_reg_r rho _ _ hr).
    replace (s/rho*rho) with s by (field;lra).
    apply (Rmult_le_reg_r s _ _ hs). nra.
Qed.

Lemma sum_pos (j:nat->R) (n:nat) (nn:forall k,(k<n)%nat -> 0<=j k) :
  0<=addRows j n.
Proof.
  induction n as [|n ih].
  - cbn [addRows]. lra.
  - cbn [addRows]. apply Rplus_le_le_0_compat.
    + apply ih. intros k hk. apply nn. lia.
    + apply nn. lia.
Qed.

Theorem late_rows (rho:R) (n:nat) (s c j:nat->R)
    (pay:forall i,(i<n)%nat -> Pays rho (s i) (c i) (j i)) (i:nat) (hi:(i<n)%nat) :
    j i <= addRows j n.
Proof.
  induction n as [|n ih].
  - lia.
  - assert (nn:forall k,(k<S n)%nat -> 0<=j k).
    { intros k hk. specialize (pay k hk 0). nra. }
    cbn [addRows]. destruct (Nat.eq_dec i n) as [e|ne].
    + rewrite e. pose proof (sum_pos j n (fun k h => nn k ltac:(lia))). lra.
    + specialize (ih (fun k h => pay k ltac:(lia)) ltac:(lia)).
      specialize (nn n ltac:(lia)). lra.
Qed.

Theorem never_zero (rho:R) (n:nat) (s c j:nat->R) (hr:0<rho)
    (pay:forall i,(i<n)%nat -> Pays rho (s i) (c i) (j i))
    (hit:exists i,(i<n)%nat /\ 0<s i /\ c i=s i) : 0<addRows j n.
Proof.
  destruct hit as [i [hi [hs e]]].
  destruct (first_paid _ _ _ _ hr hs e (pay i hi)) as [a b].
  pose proof (late_rows _ _ _ _ _ pay i hi). lra.
Qed.
Print Assumptions match_row.
Print Assumptions first_paid.
Print Assumptions late_rows.
Print Assumptions never_zero.
