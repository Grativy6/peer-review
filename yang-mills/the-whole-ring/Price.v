From Stdlib Require Import Reals Lra.
Open Scope R_scope.
Theorem variance (z u v:R) (small:10*z<=1) (diag:(1-z)/4<=u)
    (mean:v^2<=z) : 1/8<=u-v^2.
Proof. lra. Qed.
Theorem marked (k l b:R) (p:1<=b) (h:0<=l) (many:l<=7*k) :
    l/(35*b)<=k/(1+4*b).
Proof.
 apply Rmult_le_reg_r with ((35*b)*(1+4*b)); [nra|].
 replace (l/(35*b)*(35*b*(1+4*b))) with (l*(1+4*b)) by (field;lra).
 replace (k/(1+4*b)*(35*b*(1+4*b))) with (k*(35*b)) by (field;lra).
 nra.
Qed.
Theorem lift (v m j r:R) (p:1/8<=v) (h:j<=v) (g:1<=r)
    (cap:m<=j+(r-1)/4) : m<=2*r*v.
Proof. nra. Qed.
Theorem costs (x y m:R) (hm:0<=m) (cs:x^2<=m*y) (low:y<=x) : x<=m.
Proof. nra. Qed.
Theorem mass (v k z r:R) (hp:1/8<=v) (p:0<=z)
    (small:k<=z) (big:r*v<=k) : r<=8*z.
Proof. destruct (Rle_dec r 0); nra. Qed.
Theorem leak (a b c d:R) (p:0<=c) (h:0<=d)
    (start:a^2<=b*d) (bound:b<=c^2*d) : Rabs a<=c*d.
Proof.
 apply (Rmult_le_compat_r _ _ _ h) in bound.
 assert (q:0<=c*d) by nra.
 assert (w:a^2<=(c*d)^2) by lra.
 unfold Rabs. destruct Rcase_abs; nra.
Qed.
Theorem tangent (x t:R) : exp t*(1+x-t)<=exp x.
Proof.
 destruct (Req_dec x t) as [->|ne]; [nra|].
 pose proof (Rlt_le _ _ (exp_ineq1 (x-t) ltac:(lra))) as e.
 apply (Rmult_le_compat_l (exp t) _ _ (Rlt_le _ _ (exp_pos t))) in e.
 rewrite <- exp_plus in e. replace (t+(x-t)) with x in e by ring. lra.
Qed.
Theorem concave (x t p:R) (hp:0<=p) (pu:p<=1) :
    exp (p*x)<=(1-p)*exp(p*t)+p*exp((p-1)*t)*exp x.
Proof.
 pose proof (tangent (p*t) (p*x)) as a.
 pose proof (tangent ((p-1)*t+x) (p*x)) as b.
 apply (Rmult_le_compat_l (1-p) _ _ ltac:(lra)) in a.
 apply (Rmult_le_compat_l p _ _ hp) in b.
 rewrite exp_plus in b. lra.
Qed.
Print Assumptions variance.
Print Assumptions marked.
Print Assumptions lift.
Print Assumptions costs.
Print Assumptions mass.
Print Assumptions leak.
Print Assumptions tangent.
Print Assumptions concave.
