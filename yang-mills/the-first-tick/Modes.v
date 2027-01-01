From Stdlib Require Import Reals Lra.
Open Scope R_scope.
Definition atom (r:R) (n:nat) := (1-r)/(1+r)*r^n.

Theorem falling (r:R) (p:0<=r) (h:r<=1) (k:nat) :
  0<=atom r k /\ atom r k<=1 /\ atom r (S k)<=atom r k.
Proof.
 assert (m:0<1+r) by lra.
 assert (t:0< / (1+r)) by (apply Rinv_0_lt_compat; lra).
 assert (v:0<=(1-r)/(1+r)) by (unfold Rdiv; nra).
 assert (w:(1-r)/(1+r)<=1).
 { apply (Rmult_le_reg_r (1+r)); [lra|].
   replace ((1-r)/(1+r)*(1+r)) with (1-r) by (field;lra). lra. }
 assert (a:0<=r^k) by (apply pow_le;assumption).
 assert (b:r^k<=1).
 { clear a. induction k; simpl; [lra|].
   pose proof (pow_le r k p). nra. }
 unfold atom. simpl pow. pose proof (Rmult_le_pos _ _ v a). repeat split; nra.
Qed.

Theorem first (r:R) (p:0<=r) : atom r 1<=3/16.
Proof.
 unfold atom. apply (Rmult_le_reg_r (1+r)); [lra|].
 replace ((1-r)/(1+r)*r^1*(1+r)) with ((1-r)*r) by (field;lra).
 pose proof (Rle_0_sqr (32*r-13)). unfold Rsqr in *. nra.
Qed.

Theorem floor_sum (r:R) (p:0<=r) (h:r<=1) (k:nat) :
 (INR k+1)*((1-r)*r^k)<=1-r^(k+1).
Proof.
 induction k.
 - simpl. lra.
 - rewrite S_INR. rewrite Nat.add_1_r in *.
   assert (z:0<=r^k) by (apply pow_le;assumption).
   assert (d:(1-r)*r^(S k)<=(1-r)*r^k) by (apply Rmult_le_compat_l; [lra|simpl; nra]).
   apply (Rmult_le_compat_l (INR k+1) _ _ ltac:(pose proof (pos_INR k); lra)) in d.
   simpl pow in *. lra.
Qed.
Theorem tail (r:R) (p:0<=r) (h:r<=1) (k:nat) : atom r k<=1/(INR k+1).
Proof.
 assert (t:0<=r^k) by (apply pow_le;assumption).
 assert (l:atom r k<=(1-r)*r^k).
 { unfold atom. apply Rmult_le_compat_r; [assumption|].
   apply (Rmult_le_reg_r (1+r)); [lra|].
   replace ((1-r)/(1+r)*(1+r)) with (1-r) by (field;lra). nra. }
 eapply Rle_trans; [exact l|]. pose proof (pos_INR k).
 apply (Rmult_le_reg_r (INR k+1)); [lra|].
 replace (1/(INR k+1)*(INR k+1)) with 1 by (field;lra).
 pose proof (floor_sum _ p h k).
 pose proof (pow_le r (k+1)%nat p). lra.
Qed.
Theorem normalized (c v m e:R) (hm:Rabs m<=1) (hv:3/16<=v)
  (num:Rabs(c-3/8*m)<=e) (den:Rabs(v-3/8)<=e) :
  Rabs(c/v-m)<=32/3*e.
Proof.
 assert (p:0<v) by lra.
 apply (Rmult_le_reg_r v); [lra|].
 rewrite <- (Rabs_right v ltac:(lra)) at 2.
 replace (Rabs (c/v-m)*Rabs v) with (Rabs(c-v*m)).
 2:{ rewrite <- Rabs_mult. f_equal. field. lra. }
 assert (d:Rabs(m*(v-3/8))<=e).
 { rewrite Rabs_mult. pose proof (Rabs_pos (v-3/8)). nra. }
 clear hm den. pose proof (Rabs_pos (c-3/8*m)).
 unfold Rabs in *. repeat destruct Rcase_abs; nra.
Qed.
Print Assumptions falling.
Print Assumptions first.
Print Assumptions floor_sum.
Print Assumptions tail.
Print Assumptions normalized.
