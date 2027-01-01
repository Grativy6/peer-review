From Stdlib Require Import Reals Lra.
Open Scope R_scope.

Theorem similarity (f z:R) :
    4^2*f/8^2=f/4 /\ z/8^2=z/64.
Proof. split; field. Qed.

Theorem normalized (s d f:R) (hs:0<s) (h:f=s*d) :
    (0<d <-> 0<f) /\ (d<0 <-> f<0).
Proof. split; split; intro; nra. Qed.

Theorem ratio (v r2 d2:R) (h: -d2-4*v^2+2*v^2+2*r2=d2) :
    r2=d2+v^2.
Proof. lra. Qed.

Theorem clockless (p q a b:R) :
    p*(b*p^3+3*a*p*q)-3*q*(a*p^2)=p^4*b.
Proof. ring. Qed.

Theorem survives (p q r t:R) (hq:0<q) (hr:r<0)
    (ht:3*q*r<p*t) : 0<p*t-3*q*r /\ 0< -(3*q*r).
Proof. split; nra. Qed.
Print Assumptions similarity.
Print Assumptions normalized.
Print Assumptions ratio.
Print Assumptions clockless.
Print Assumptions survives.
