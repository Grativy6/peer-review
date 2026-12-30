From Stdlib Require Import Reals Lra Lia Lists.List.
Require Import Reports Shift Twin Forever Readers Guard GuardAnchor.
Import ListNotations.
Open Scope R_scope.
Inductive Row (a:R) : list report -> R -> R -> Prop :=
  empty_row : Row a [] 0 0
| next_row : forall (z:report) zs s c (f y:R),
    (y = shift_mean (fst z/4) (4*snd z) \/ y = shift_mean (4*fst z) (snd z/4)) ->
    Row a zs s c -> Row a (z::zs) (weight z*f^2+s) (f*weight z*a*(signal z-y)+c).

Theorem scan_certificate (a s c:R) (xs:list report) (l:nat)
    (r:Row a xs s c) (ok:Forall (legal l) xs) (k:R) :
    Scan a xs (2*k*c-k^2*s).
Proof.
  induction r as [|z zs s c f y flip rest ih].
  - replace (2*k*0-k^2*0) with 0 by ring. constructor.
  - inversion ok as [|x xx hz hx]; subst.
    destruct hz as [u [v _]].
    replace (2*k*(f*weight z*a*(signal z-y)+c)-k^2*(weight z*f^2+s)) with
      ((2*(k*f)*weight z*a*(signal z-y)-weight z*(k*f)^2)+(2*k*c-k^2*s)) by ring.
    apply scan_add.
    + exists (k*f),(weight z),y. split.
      * unfold weight. lra.
      * split. exact flip. reflexivity.
    + exact (ih hx).
Qed.

Inductive Choir (n t:nat) (eta:R) : nat -> R -> Prop :=
  empty_choir : Choir n t eta O 0
| next_reader : forall k s c r, Row (rate n^t) (reports n) s c ->
    eta*s <= Rabs c -> Choir n t eta k r -> Choir n t eta (S k) (s/5^n+r).

Theorem bill_certificate (n t k:nat) (eta r:R) (h:Choir n t eta k r) (pos:0<eta) :
    exists x, Bill n t k x /\ eta^2*r<=x.
Proof.
  induction h as [|k s c r row clear rest ih].
  - exists 0. split. constructor. nra.
  - destruct ih as [x [bill le]].
    assert (use:forall z:R, eta^2*s <= 2*z*c-z^2*s ->
      exists y, Bill n t (S k) y /\ eta^2*(s/5^n+r)<=y).
    { intros z hz. exists ((2*z*c-z^2*s)/5^n+x). split.
      - apply bill_add. exact (scan_certificate _ _ _ _ _ row (reports_legal n) z). exact bill.
      - assert (p : 0 <= / (5^n)) by (left;apply Rinv_0_lt_compat;apply positive_power;lra).
        pose proof (Rmult_le_compat_r _ _ _ p hz).
        unfold Rdiv. nra. }
    apply (Rmult_le_compat_l eta _ _ (Rlt_le _ _ pos)) in clear.
    unfold Rabs in clear. destruct (Rcase_abs c).
    + apply (use (-eta)). nra.
    + apply (use eta). nra.
Qed.

Theorem anchor_dominates (n t:nat) :
  (rate (S n)^t)^2*energy (S n) <= anchor n t.
Proof.
  rewrite anchor_exact.
  replace (2*t)%nat with (t+t)%nat by lia.
  rewrite pow_add.
  replace ((rate (S n)^t)^2) with (rate (S n)^t*rate (S n)^t) by ring.
  apply Rmult_le_compat_l. nra.
  destruct (energy_bounds (S n)). lra.
Qed.

Theorem whole_choir (eta eps:R) (hp:0<eta) (ep:0<eps) :
  exists N:nat, forall n:nat, (N<=n)%nat -> forall t:nat, forall r H:R,
    anchor n t<=H -> Choir (S n) t eta (S n) r -> r/H<eps.
Proof.
  assert (pe : 0<eta^2*eps) by (apply Rmult_lt_0_compat;[now apply positive_power|exact ep]).
  destruct (any_reader _ pe) as [N h].
  exists N. intros n hn t r H big bill.
  destruct (bill_certificate _ _ _ _ _ bill hp) as [x [bx good]].
  destruct (h (S n) ltac:(lia)) as [_ [_ a]]. specialize (a t x bx).
  pose proof (energy_live (S n) ltac:(lia)) as e.
  assert (p:0<rate (S n)) by (unfold rate;lra).
  assert (d:0<(rate (S n)^t)^2*energy (S n)) by
      (apply Rmult_lt_0_compat; [apply positive_power;apply positive_power|];assumption).
  apply (Rmult_lt_compat_r _ _ _ d) in a.
  replace (x/((rate (S n)^t)^2*energy (S n))*((rate (S n)^t)^2*energy (S n))) with x
     in a by (field; nra).
  pose proof (anchor_pos n t).
  apply (Rmult_lt_reg_r H _ _ ltac:(lra)).
  replace (r/H*H) with r by (field; lra).
  apply (Rmult_lt_reg_l (eta^2) _ _ ltac:(nra)).
  pose proof (Rmult_le_compat_l (eta^2*eps) _ _ ltac:(nra)
    (Rle_trans _ _ _ (anchor_dominates n t) big)). nra.
Qed.

Print Assumptions scan_certificate.
Print Assumptions bill_certificate.
Print Assumptions anchor_dominates.
Print Assumptions whole_choir.
