From Stdlib Require Import Reals Lra.
Open Scope R_scope.
Definition change (s t:R) := (Rmax s 0 - Rmax t 0)^2 + (Rmax (-s) 0 - Rmax (-t) 0)^2.
Theorem split (s t:R) :
    (s-t)^2 <= 2*change s t /\ change s t <= (s-t)^2.
Proof.
 unfold change,Rmax. pose proof (Rle_0_sqr (s+t)). pose proof (Rle_0_sqr (s-t)).
 unfold Rsqr in *.
 repeat destruct Rle_dec; split; nra.
Qed.

Definition bill (a b c d:R) := (change (a-c) (b-d) + change (a-d) (b-c))/4.
Theorem bracket (a b c d:R) :
    ((a-b)^2+(c-d)^2)/4 <= bill a b c d /\ bill a b c d <= ((a-b)^2+(c-d)^2)/2.
Proof.
 destruct (split (a-c) (b-d)). destruct (split (a-d) (b-c)).
 unfold bill. split; lra.
Qed.
Theorem sharp : bill 1 0 0 1 = 1/2 /\ bill 2 1 0 0 = 1/2.
Proof.
 assert (val: forall s t:R, 0<=s -> t<=0 -> change s t=s^2+t^2).
 { intros. unfold change,Rmax. repeat destruct Rle_dec; nra. }
 assert (flat:change (1-1) (0-0)=0) by (rewrite val by lra; lra).
 assert (one:change (1-0) (0-1)=2) by (rewrite val by lra; lra).
 assert (two:change (2-0) (1-0)=1) by (unfold change,Rmax; repeat destruct Rle_dec; lra).
 unfold bill. rewrite one, flat, two. split; lra.
Qed.
Theorem price (p m e d:R) (hm:0<=m) (paid:m*p<=e) (detector:d^2<=4*p) :
 m*d^2<=4*e.
Proof. apply (Rmult_le_compat_l m _ _ hm) in detector. lra. Qed.
Theorem outside (p m e:R) (hp:0<p) : m<=e/p <-> m*p<=e.
Proof.
 replace e with (e/p*p) at 2 by (unfold Rdiv; field; lra).
 split; intro H.
 - apply Rmult_le_compat_r; lra.
 - apply Rmult_le_reg_r with p; lra.
Qed.
Print Assumptions split.
Print Assumptions bracket.
Print Assumptions sharp.
Print Assumptions price.
Print Assumptions outside.
