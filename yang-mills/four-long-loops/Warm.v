From Stdlib Require Import Reals Lra.
Open Scope R_scope.
Theorem axial (b k B v:R) (beta:1<=b) (small:k<=6*b) (positive:0<=k)
    (nonneg:0<=v) (ibp:3<=(4+k)*B) (stein:B<=(3+2*k)*v) :
    1<=50*b^2*v.
Proof.
 assert (h:B<=15*b*v) by nra.
 assert (g:0<=B) by nra.
 assert (a:3<=10*b*B) by nra.
 apply (Rmult_le_compat_l b _ _ ltac:(lra)) in h. lra.
Qed.
Theorem transverse (k B:R) (positive:0<=k) (nonneg:0<=B)
    (ibp:3<=(4+k)*B) : 1-B/3<=(3+2*k)*(B/3).
Proof. nra. Qed.
Theorem shrink (b k m B:R) (hb:0<b) (hk:k<=6*b)
    (p:0<=B) (mom:3*m<=k*B) (v:B<=1-m^2) : m<=4*b/(1+4*b).
Proof.
 assert (h:B<=2*(1-m)) by nra.
 apply (Rmult_le_reg_r (1+4*b)); [lra|].
 replace (4*b/(1+4*b)*(1+4*b)) with (4*b) by (field;lra).
 nra.
Qed.
Theorem sixty_three (a b c d z:R) (s:Rabs(a-b/4)<=3*z/4)
    (t:Rabs(b-c/4)<=3*z/4) (u:Rabs(c-d/4)<=3*z/4) : Rabs(64*a-d)<=63*z.
Proof. unfold Rabs in *. repeat destruct Rcase_abs; lra. Qed.
Theorem raw (z:R) (lo:1/4<=z) (hi:z<=1) :
    4*z+24*z^2+64*z^3+64*z^4<=156*z^2.
Proof.
 assert (a:4*z<=20*z^2-16*z^3).
 { assert (q:0<=z*(z-1/4)*(1-z)) by (repeat apply Rmult_le_pos;lra). lra. }
 assert (b:z^3<=z^2) by (apply (Rmult_le_compat_l (z^2) _ _ ltac:(nra)) in hi;lra).
 assert (c:z^4<=z^3) by (apply (Rmult_le_compat_l (z^3) _ _ ltac:(apply pow_le;lra)) in hi;lra).
 lra.
Qed.
Theorem tangent (z p:R) (lo:0<=z) (hi:z<=1/4) (lim:p^2<=1) :
    (16+32*p^2)*z^2+160*z^3+624*z^4+1152*z^5+768*z^6<=148*z^2.
Proof.
 assert (b:forall k:nat,z^(S k)<=z^k/4).
 { intro k. pose proof (Rmult_le_compat_l (z^k) _ _ (pow_le _ _ lo) hi). simpl. lra. }
 pose proof (b 2%nat). pose proof (b 3%nat). pose proof (b 4%nat). pose proof (b 5%nat).
 apply (Rmult_le_compat_r (z^2) _ _ ltac:(nra)) in lim. lra.
Qed.
Theorem transfer (V J M:R) (hp:0<V) (hj:0<=J)
    (cs:V^2<=J*M) (price:M<=7801*V) : V<=7801*J.
Proof. apply (Rmult_le_reg_r V);[exact hp|nra]. Qed.
Theorem warm_bound (z V J M:R) (hp:0<V) (hj:0<=J)
    (upper:J<=V) (cs:V^2<=J*M) (v:z^2<=50*V)
    (bound:M<=J+156*z^2 \/ M<=J+60*V+148*z^2) :
    V<=7801*J.
Proof. apply (transfer V J M hp hj cs). destruct bound; lra. Qed.
Print Assumptions axial.
Print Assumptions transverse.
Print Assumptions shrink.
Print Assumptions sixty_three.
Print Assumptions raw.
Print Assumptions tangent.
Print Assumptions transfer.
Print Assumptions warm_bound.
