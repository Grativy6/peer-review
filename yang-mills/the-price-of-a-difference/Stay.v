From Stdlib Require Import Reals Lra Lia.
Open Scope R_scope.
Theorem bend (c z:R) (n:nat) (h:0<=z) :
  0 <= z^(n+2)-2*c*z^(n+1)+c^2*z^n.
Proof.
 rewrite !pow_add.
 replace (z^n*z^2 - 2*c*(z^n*z^1)+c^2*z^n) with (z^n*(z-c)^2) by ring.
 apply Rmult_le_pos; [apply pow_le; exact h | rewrite <- Rsqr_pow2; apply Rle_0_sqr].
Qed.
Theorem stay (u:nat -> R) (c:R) (p:0<=c)
    (start:c*u 0%nat <= u 1%nat)
    (square:forall n,0<=u (n+2)%nat-2*c*u (n+1)%nat+c^2*u n) (k:nat) :
    c^k*u 0%nat <= u k /\ c*u k <= u (k+1)%nat.
Proof.
 induction k as [|k [lo hi]].
 - simpl. split; lra.
 - specialize (square k). rewrite Nat.add_1_r in hi, square.
   replace (k+2)%nat with (S (S k)) in square by lia.
   rewrite Nat.add_1_r. split.
   + simpl. rewrite Rmult_assoc. eapply Rle_trans; [|exact hi].
     apply Rmult_le_compat_l; assumption.
   + apply (Rmult_le_compat_l c _ _ p) in hi. lra.
Qed.
Theorem survivor (a v m:R) (ha:0<=a)
    (vac:2*m<=v) (loss:R) (bound:a*(v-m)<=loss) :
    a*v<=2*loss.
Proof. apply (Rmult_le_compat_l a _ _ ha) in vac. lra. Qed.
Theorem choose_real (s t u v c:R) (p:0<s+t)
    (su:0<=s) (tu:0<=t) (u0:0<=u) (v0:0<=v) (low:u+v<=c*(s+t)) :
    (0<s /\ u<=c*s) \/ (0<t /\ v<=c*t).
Proof.
 destruct (Req_dec s 0); [subst;right;split;lra|].
 destruct (Req_dec t 0); [subst;left;split;lra|].
 destruct (Rle_dec u (c*s)); [left|right]; split;lra.
Qed.
Print Assumptions bend.
Print Assumptions stay.
Print Assumptions survivor.
Print Assumptions choose_real.
