From Stdlib Require Import Reals Lra.
Open Scope R_scope.

Theorem selector (s c d:R) : (-s)*c/d = -(s*c/d).
Proof. unfold Rdiv. ring. Qed.

Theorem feedback {A B C:Type} (H:A->B) (Y:C->A) (rho:B->B)
    (hr:forall b, rho (rho b)=b) (y:A) (v:C) :
    rho (H (Y v)) = rho (H y) <-> H (Y v) = H y.
Proof.
  split; intro e.
  - apply (f_equal rho) in e. now rewrite !hr in e.
  - now rewrite e.
Qed.

Theorem quiet {A:Type} (read:R->R->A) (L t:R) :
  read (L+t) ((L+t)^2+L^2)=read (L+t) ((L+t)^2+(-L)^2).
Proof. replace ((-L)^2) with (L^2) by ring. reflexivity. Qed.

Definition outer (L s t:R) := (L-3*t)^2+L^2+(s*L-t)^2.
Theorem outer_split (L t:R) : outer L (-1) t - outer L 1 t=4*L*t.
Proof. unfold outer. ring. Qed.

Theorem orbit_spin (L s:R) :
    L-L/5=4*L/5 /\
    s*L-(s*L/5*5-L/5)=L/5 /\
    -4*L-(-(L/5)*5)= -3*L.
Proof. repeat split; field. Qed.

Theorem inner_spin (a u v:R) :
    -a*v+a*v=0 /\
    (a*(3*u)-a*u)+((-a)*(-3*u)-a*u)-(-2*a)*(-2*u)=0 /\
    a*v+a*v+(-2*a)*(-2*v)=6*a*v.
Proof. repeat split; ring. Qed.

Theorem arm_slope (a u:R) :
    2*(3*a*(3*u)+a*(3*u))-2*(3*a*(-3*u)+(-a)*(3*u))=48*a*u.
Proof. ring. Qed.

Definition bend (a L z kA kB kC:R) :=
  2*((3*a*((L-a)*kA-(L+2*a)*kC)+a*((z-a)*kA-z*kC)) -
     (3*a*((L-a)*kB-(L+2*a)*kC)-a*((z+a)*kB-z*kC))).

Theorem arm_bend (a L u v w:R) :
    bend a L L u v w=2*a*(4*(L-a)*u-(2*L-4*a)*v-2*L*w) /\
    bend a L (-L) v u w= -bend a L L u v w.
Proof. unfold bend. split; ring. Qed.

Theorem clear (x p q:R) (hx:0<x) (h:x<1/2) (hp:1<p) (hq:1<q) :
    4*x < 4/(1-x)^2 - (2-4*x)/p^3 - 2/q^3.
Proof.
  assert (ha:0<1-x) by lra.
  assert (hb:0<(1-x)^2) by (apply pow_lt; exact ha).
  assert (hc:1<p^3) by nra.
  assert (hd:1<q^3) by nra.
  assert (k:4 < 4/(1-x)^2).
  { apply Rmult_lt_reg_r with (r:=(1-x)^2); [exact hb|].
    replace (4/(1-x)^2*(1-x)^2) with 4 by (field; lra). nra. }
  assert (j:(2-4*x)/p^3 < 2-4*x).
  { apply Rmult_lt_reg_r with (r:=p^3); [lra|].
    replace ((2-4*x)/p^3*p^3) with (2-4*x) by (field; lra). nra. }
  assert (i:2/q^3 < 2).
  { apply Rmult_lt_reg_r with (r:=q^3); [lra|].
    replace (2/q^3*q^3) with 2 by (field; lra). lra. }
  lra.
Qed.

Theorem two_axes (a b c d x y u v:R) (hd:a*d-b*c<>0)
     (h1:a*x+b*y=a*u+b*v) (h2:c*x+d*y=c*u+d*v) :
     x=u /\ y=v.
Proof.
  split; apply Rmult_eq_reg_l with (r:=a*d-b*c); try assumption.
  - pose proof (f_equal (fun t:R => d*t) h1).
    pose proof (f_equal (fun t:R => b*t) h2). nra.
  - pose proof (f_equal (fun t:R => c*t) h1).
    pose proof (f_equal (fun t:R => a*t) h2). nra.
Qed.
Print Assumptions selector.
Print Assumptions feedback.
Print Assumptions quiet.
Print Assumptions outer_split.
Print Assumptions orbit_spin.
Print Assumptions inner_spin.
Print Assumptions arm_slope.
Print Assumptions arm_bend.
Print Assumptions clear.
Print Assumptions two_axes.
