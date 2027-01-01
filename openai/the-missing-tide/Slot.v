From Stdlib Require Import Reals Lra.
Open Scope R_scope.

Definition q (l d:R) := (3*l^2-d)/2.
Definition c (l d:R) := (5*l^3-3*l*d)/2.
Definition term (p:R->R->R) (b h x y z:R) :=
  p (b*x+h*z) ((b^2+h^2)*(x^2+y^2+z^2)).
Definition contrast (p:R->R->R) (t x y z:R) :=
  term p 1 (2*t) x y z + term p 2 (-t) x y z -
  term p 1 0 x y z - term p 2 0 x y z.

Theorem cubic_jet (l d k:R) :
  2*k + 2*l*q l d - 2*l*(2*q l d + l^2) + d*2*l = 0 <-> k=c l d.
Proof. unfold q, c. split; intros; nra. Qed.

Theorem quiet (t x y z:R) :
  contrast q t x y z = 5/2*t^2*(2*z^2-(x^2+y^2)).
Proof. unfold contrast, term, q. field. Qed.

Theorem leak (t x y z:R) :
  contrast c t x y z =
  -9*t^2*x*(x^2+y^2-4*z^2) - 15/2*t*z*(x^2-y^2)
  + (3*t+7*t^3)/2*z*(2*z^2-3*(x^2+y^2)).
Proof. unfold contrast, term, c. field. Qed.

Definition mean (t:R) := (3/4 - (1+(2*t)^2)/2) + (3*4/4 - (4+(-t)^2)/2).
Definition first (t:R) := (1-4*(2*t)^2)+2*(4-4*(-t)^2).

Theorem trade (t:R) :
  mean t = (15+5*first t)/48 /\ mean t = 5/4 - 5/2*t^2.
Proof. unfold mean, first. split; field. Qed.

Theorem short_blind (w:R) :
  w*(0+2*0)=0 /\ -w^2*(1+4*(-1/4))=0.
Proof. split; field. Qed.

Definition pick (w y1 y3:R) := (y3+4*w^2*y1)/(3*w^2).

Theorem remove_second (w a b s r:R) (hw:w<>0) :
  pick w (w*(b+2*r)) (-w^3*(b+8*r)) = w*b /\
  pick w (-w^2*(a+4*s)) (w^4*(a+16*s)) = -w^2*a.
Proof. unfold pick. split; field; assumption. Qed.

Definition project (x y a b:R) := (x*a+y*b)/(a^2+b^2).

Theorem decode (t a b:R) (h:0<a^2+b^2) :
  5/4 - 5/2*project (t^2*a) (t^2*b) a b = mean t.
Proof. rewrite (proj2 (trade t)). unfold project. field. lra. Qed.

Theorem stability (a b x y u e:R) (h:0<a^2+b^2)
    (he:(x-u*a)^2+(y-u*b)^2 <= e^2*(a^2+b^2)) :
    (project x y a b-u)^2 <= e^2.
Proof.
  unfold project. apply Rmult_le_reg_r with (r:=(a^2+b^2)^2).
  - apply pow_lt. exact h.
  - replace (((x*a+y*b)/(a^2+b^2)-u)^2*(a^2+b^2)^2)
      with ((x*a+y*b-u*(a^2+b^2))^2) by (field; lra).
    replace (e^2*(a^2+b^2)^2) with ((e^2*(a^2+b^2))*(a^2+b^2)) by ring.
    eapply Rle_trans; [|exact (Rmult_le_compat_r _ _ _ (Rlt_le _ _ h) he)].
    replace (((x-u*a)^2+(y-u*b)^2)*(a^2+b^2))
      with ((x*a+y*b-u*(a^2+b^2))^2+(a*y-b*x)^2) by ring.
    generalize ((x*a+y*b-u*(a^2+b^2))^2). intro k.
    rewrite <- (Rplus_0_r k) at 1. apply Rplus_le_compat_l. apply pow2_ge_0.
Qed.

Theorem patch (a b t s x y:R) (ha:0<=a) (hb:0<=b)
    (ht:1/4<=t) (hs:1/4<=s)
    (hi:a<=x+(a+b)/8) (ho:(t+s)*b<=y+(a+b)/8) :
    a+b<=4*(x+y).
Proof. nra. Qed.

Print Assumptions cubic_jet.
Print Assumptions quiet.
Print Assumptions leak.
Print Assumptions trade.
Print Assumptions short_blind.
Print Assumptions remove_second.
Print Assumptions decode.
Print Assumptions stability.
Print Assumptions patch.
