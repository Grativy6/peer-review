From Stdlib Require Import Reals Lra Lia Lists.List.
Require Import Reports Twin Guard.
Import ListNotations.
Open Scope R_scope.

Definition branch (a b:R) (z:report) : report := (a*fst z,b*snd z).
Definition projected (n:nat) (a b:R) :=
  total (fun z => signed_row (branch a b z)) (reports n) /
  total (fun z => weight (branch a b z)) (reports n).

Lemma conditional_totals (a b:R) (ha:0<a) (hb:0<b)
    (n:nat) (xs:list report) (h:Forall (legal n) xs) :
    total (fun z => signed_row (branch a b z)) xs =
      (a*total col_u xs - b*total col_v xs)/2 /\
    total (fun z => weight (branch a b z)) xs =
      (a*total col_u xs + b*total col_v xs)/2.
Proof.
  induction h as [|z xs hz hx ih].
  - cbn [total]. split; field.
  - destruct ih as [p q]. destruct hz as [u [v _]].
    assert (one : signed_row (branch a b z) = (a*fst z-b*snd z)/2).
    { unfold signed_row, weight, signal, branch. cbn [fst snd]. field. nra. }
    assert (two : weight (branch a b z) = (a*fst z+b*snd z)/2) by reflexivity.
    cbn [total]. rewrite one, two, p, q. unfold col_u,col_v. split; field.
Qed.

Theorem projected_value (n:nat) (a b:R) (ha:0<a) (hb:0<b) :
    projected n a b = (a-b)/(a+b).
Proof.
  destruct (conditional_totals _ _ ha hb n _ (reports_legal n)) as [p q].
  destruct (column_masses n) as [u [v _]].
  unfold projected. rewrite p,q,u,v.
  pose proof (positive_power 5 n ltac:(lra)). field. nra.
Qed.

Definition anchor (n t:nat) :=
  (rate (S n)^t * (projected n 4 1 - projected n 1 4))^2.

Theorem anchor_exact (n t:nat) : anchor n t = rate (S n)^(2*t)%nat*(36/25).
Proof.
  unfold anchor. rewrite (projected_value n 4 1 ltac:(lra) ltac:(lra)).
  rewrite (projected_value n 1 4 ltac:(lra) ltac:(lra)).
  replace (2*t)%nat with (t+t)%nat by lia.
  rewrite pow_add. field.
Qed.

Theorem anchor_pos (n t:nat) : 0 < anchor n t.
Proof.
  pose proof (energy_live (S n) ltac:(lia)).
  rewrite anchor_exact. apply Rmult_lt_0_compat.
  - apply positive_power. unfold rate. lra.
  - lra.
Qed.

Definition protectedMass (n t:nat) := rate (S n)^(2*t)%nat * guard n.

Theorem fraction_exact (n t:nat) : protectedMass n t / anchor n t = guard_ratio n t.
Proof. rewrite anchor_exact. reflexivity. Qed.

Theorem pool_small (eps:R) (he:0<eps) :
  exists N:nat, forall n:nat, (N<=n)%nat -> forall t:nat, forall H:R,
    anchor n t<=H -> 0 < protectedMass n t/H < eps.
Proof.
  destruct (guard_uniform eps he) as [N h].
  exists N. intros n hn t H b.
  specialize (h n hn t). rewrite <- fraction_exact in h.
  pose proof (anchor_pos n t) as p.
  destruct h as [u v].
  apply (Rmult_lt_compat_r _ _ _ p) in u.
  apply (Rmult_lt_compat_r _ _ _ p) in v.
  replace (protectedMass n t / anchor n t * anchor n t) with (protectedMass n t)
     in u,v by (field;lra).
  assert (z : 0 < H) by lra.
  split; apply (Rmult_lt_reg_r H _ _ z);
     replace (protectedMass n t/H*H) with (protectedMass n t) by (field;lra); nra.
Qed.
Print Assumptions projected_value.
Print Assumptions anchor_exact.
Print Assumptions anchor_pos.
Print Assumptions fraction_exact.
Print Assumptions pool_small.
