From Stdlib Require Import Reals Lra.
Open Scope R_scope.

Definition quad (w l d:R) := w*(3*l^2-d)/2.
Definition avg (w u v d:R) := w*(3*(u^2+v^2)/4-d/2).
Definition recover (w u v a:R) := 3*(u^2+v^2)/2-2*a/w.

Theorem jet (w l d c:R) (hw:0<w) :
  2*w*c+(w*l)^2-4*l*w*(w*l)+d*w^2=0 <-> c=quad w l d.
Proof.
  unfold quad. split.
  - intro e. apply Rmult_eq_reg_l with (r:=w); nra.
  - intros ->. field.
Qed.

Theorem mean_axes (w u v d:R) :
  (quad w u d + quad w v d)/2 = avg w u v d.
Proof. unfold quad, avg. field. Qed.

Theorem repair (w u v d:R) (hw:0<w) :
  recover w u v (avg w u v d) = d.
Proof. unfold recover, avg. field. lra. Qed.

Theorem geometry (u v h d:R) (hd:u^2+v^2+h^2=d) (hp:0<d) :
  (u/d)^2+(v/d)^2+(h/d)^2=1/d.
Proof.
  transitivity ((u^2+v^2+h^2)/d^2). field. lra.
  rewrite hd. field. lra.
Qed.

Definition top (B x r t:R) (m:nat) :=
  B/((1+t)*r) * ((1+t)*x / ((1+t)*r)^2)^m.

Theorem collision (t:R) (ht: -1<t) (m:nat) (r:R) (hr:0<r) :
  top r (r^2) r t m=top 1 1 1 t m.
Proof. unfold top. f_equal. field. split; lra. f_equal. field. split; lra. Qed.

Theorem split :
  avg 1 1 0 (1^2+0^2+0^2) = 1/4 /\ avg 1 1 0 (1^2+0^2+1^2) = -1/4.
Proof. unfold avg. split; field. Qed.

Definition view (w u v h x y z:R) :=
  quad w (u*x+v*y+h*z) ((u^2+v^2+h^2)*(x^2+y^2+z^2)).

Theorem yaw (w u v h x y z:R) :
  (view w u v h x y z + view w u v h (-y) x z +
   view w u v h (-x) (-y) z + view w u v h y (-x) z)/4 =
   avg w u v (u^2+v^2+h^2)*(x^2+y^2-2*z^2).
Proof. unfold view, quad, avg. field. Qed.

Theorem response (w u v d s:R) (hw:0<w) (hs:s<>0) :
  recover w u v (-(-avg w u v d*s)/s) = d.
Proof. unfold recover, avg. field. split; lra. Qed.

Theorem critical (a b x y z:R) (hn:x^2+y^2+z^2=1) (hz:3*z^2=1) :
  a*(x^2+y^2-2*z^2)=b*(x^2+y^2-2*z^2).
Proof. replace (x^2+y^2-2*z^2) with 0 by lra. ring. Qed.

Theorem strip (k a b d:R) (hb:b<>0) :
  (k*a-k*(a-b*d))/b=k*d.
Proof. field. exact hb. Qed.

Print Assumptions jet.
Print Assumptions mean_axes.
Print Assumptions repair.
Print Assumptions geometry.
Print Assumptions collision.
Print Assumptions split.
Print Assumptions yaw.
Print Assumptions response.
Print Assumptions critical.
Print Assumptions strip.
