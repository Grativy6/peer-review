From Stdlib Require Import Reals Lra.
Open Scope R_scope.
Definition combine (a b s:R) := (a-b)/4+b*s.
Definition plain (z p:R) := combine ((1+4*z)^4) 1 (p^2).
Definition lifted (z p:R) :=
  let c := 1+4*z in let e := 1+2*z in
  let h := 1+8*z+20*z^2 in let l := z+4*z^2+12*z^3 in
  9*plain z p - 12*combine ((e+4*z)*c^3) e (p^2) +
    combine ((h+4*l)*c^3) h (p^2) + 3*combine ((e+4*z)^2*c^2) (e^2) (p^2).
Theorem first (z p:R) : plain z p=p^2+4*z+24*z^2+64*z^3+64*z^4.
Proof. unfold plain,combine. field. Qed.
Theorem second (z p:R) :
    lifted z p = p^2+4*z*(1-p^2)+(16+32*p^2)*z^2+160*z^3+624*z^4+1152*z^5+768*z^6.
Proof. unfold lifted,plain,combine. field. Qed.
Require Import Warm.
Theorem alternate (z p:R) (hz:0<z) (hi:z<=1) (hp:p^2<=1) :
    (1/4<=z /\ plain z p-p^2<=156*z^2) \/
    (z<=1/4 /\ lifted z p-p^2<=4*z*(1-p^2)+148*z^2).
Proof.
 destruct (Rle_dec (1/4) z) as [h|h].
 - left. split; [exact h|]. rewrite first. pose proof (raw z h hi). lra.
 - right. split; [lra|]. rewrite second. pose proof (tangent z p ltac:(lra) ltac:(lra) hp). lra.
Qed.
Theorem error (M v w b u:R) (noise:v<=4096/M) (bias:Rabs b<=63*u^2)
    (decomp:w=v+b^2) : w<=4096/M+3969*u^4.
Proof.
 assert (t:b^2<=(63*u^2)^2).
 { unfold Rabs in bias; destruct Rcase_abs; nra. }
 lra.
Qed.
Theorem window (s v w:R) (j:v<=7801*s)
    (cover:s<=v/15602+(1-1/15602)*w) : v<=15601*w.
Proof. lra. Qed.
Section Routes.
Variable G:Type.
Variable op:G->G->G.
Variable inv:G->G.
Variable e:G.
Local Infix "*" := op.
Hypothesis assoc:forall a b c, (a*b)*c=a*(b*c).
Hypothesis le:forall a,e*a=a.
Hypothesis re:forall a,a*e=a.
Hypothesis linv:forall a,inv a*a=e.
Hypothesis rinv:forall a,a*inv a=e.
Hypothesis rev:forall a b,inv(a*b)=inv b*inv a.
Theorem routes (a b c d p u v:G) :
    let x:=a*u*d in let y:=b*v*d in let z:=inv d*inv u*c in let h:=inv d*inv v*p*u*d in
    x*z=a*c /\ y*h*z=b*p*c /\ y*inv x*(x*z)*inv(y*h*z)=b*(v*inv u*inv p)*inv b.
Proof.
 cbv zeta.
 assert (l:forall a b, a*(inv a*b)=b) by (intros; rewrite <-assoc,rinv,le;reflexivity).
 assert (r:forall a b, inv a*(a*b)=b) by (intros; rewrite <-assoc,linv,le;reflexivity).
 repeat split; repeat rewrite rev; repeat rewrite assoc;
 repeat first [rewrite l |rewrite r|rewrite rinv|rewrite linv|rewrite le|rewrite re]; reflexivity.
Qed.
End Routes.
Print Assumptions first.
Print Assumptions second.
Print Assumptions alternate.
Print Assumptions error.
Print Assumptions window.
Print Assumptions routes.
