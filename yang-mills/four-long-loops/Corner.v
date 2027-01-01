From Stdlib Require Import Reals Lra.
Open Scope R_scope.

(* Coordinate calculations on unit quaternions. The rule of four evaluates
   quadratics with second moment I/4. No Haar or lattice measure is assumed. *)
Record Q := q { r:R; i:R; j:R; k:R }.

Definition mul (x y:Q) : Q :=
  q (r x*r y - i x*i y - j x*j y - k x*k y)
    (r x*i y + i x*r y + j x*k y - k x*j y)
    (r x*j y - i x*k y + j x*r y + k x*i y)
    (r x*k y + i x*j y - j x*i y + k x*r y).

Definition dot (x y:Q) := r x*r y + i x*i y + j x*j y + k x*k y.
Definition unit (x:Q) := dot x x = 1.
Definition e := q 1 0 0 0.
Definition I := q 0 1 0 0.
Definition J := q 0 0 1 0.
Definition K := q 0 0 0 1.
Definition minus := q (-1) 0 0 0.
Definition four (f:Q -> R) := f e + f I + f J + f K.

Definition readings (x y z h:Q) :=
  (r x, r y, r (mul x z), r (mul (mul y h) z)).
Definition w (x y z h:Q) := r x * r y * r (mul x z) * r (mul (mul y h) z).

Theorem quadratic (a b:Q) :
    four (fun x => r (mul x a) * r (mul x b)) / 4 = dot a b / 4.
Proof. unfold Rdiv, four, dot. cbn. ring. Qed.

Local Lemma select_real (f:Q -> R) :
    four (fun x => r x * f x) = f e.
Proof. unfold four. cbn. ring. Qed.

Theorem cubature (h:Q) :
    four (fun z => four (fun y => four (fun x => w x y z h))) / 64 = r h / 64.
Proof.
  assert (first : forall y z,
      four (fun x => w x y z h) = r y * (r z * r (mul (mul y h) z))).
  { intros y z. unfold w.
    unfold four. cbn. ring. }
  assert (second : forall z,
      four (fun y => four (fun x => w x y z h)) = r z * r (mul (mul e h) z)).
  { intro z. unfold four at 1. rewrite !first.
    exact (select_real (fun y => r z * r (mul (mul y h) z))). }
  unfold four at 1. rewrite !second.
  unfold Rdiv. cbn. ring.
Qed.

Theorem collision :
    unit I /\ unit e /\ unit minus /\
    readings I I e e = readings I I e minus /\ r e <> r minus.
Proof.
  unfold unit, dot, readings. cbn.
  repeat split; try ring; try lra.
  f_equal. ring.
Qed.

Local Lemma real_bound (x:Q) (hx:unit x) : -1 <= r x <= 1.
Proof.
  unfold unit, dot in hx. split; nra.
Qed.

Local Lemma translate (x a b:Q) :
    dot (mul x a) (mul x b) = dot x x * dot a b.
Proof. unfold dot. cbn. ring. Qed.

Local Lemma product (x y:Q) (hx:unit x) (hy:unit y) : unit (mul x y).
Proof. unfold unit in *. rewrite translate, hx, hy. ring. Qed.

Theorem replacement (x a b:Q) (hx:unit x) (ha:unit a) (hb:unit b) :
    Rabs (r (mul x a) * r (mul x b) - dot a b / 4) <= 3/4.
Proof.
  assert (basic : forall u v, 2*r u*r v = r (mul u v) + dot u v).
  { intros. unfold dot. cbn. ring. }
  specialize (basic (mul x a) (mul x b)).
  rewrite translate, (hx : dot x x = 1), Rmult_1_l in basic.
  pose proof (real_bound _ (product _ _ (product _ _ hx ha) (product _ _ hx hb))) as p.
  set (c := q (r b) (-i b) (-j b) (-k b)).
  assert (hc : unit c).
  { unfold unit, dot in *. unfold c. cbn. nra. }
  assert (eq : dot a b = r (mul a c)).
  { unfold c, dot. cbn. ring. }
  pose proof (real_bound _ (product _ _ ha hc)) as d.
  rewrite <- eq in d. apply Rabs_le. split; lra.
Qed.

Theorem one_leg (x z:Q) (hx:unit x) (hz:unit z) :
    Rabs (r x * r (mul x z) - r z/4) <= 3/4.
Proof.
  assert (he : unit e) by (unfold unit, dot; cbn; ring).
  pose proof (replacement x e z hx he hz) as b.
  replace (dot e z) with (r z) in b by (unfold dot; cbn; ring).
  replace (r (mul x e)) with (r x) in b by (cbn; ring).
  exact b.
Qed.

Print Assumptions quadratic.
Print Assumptions cubature.
Print Assumptions collision.
Print Assumptions replacement.
Print Assumptions one_leg.
