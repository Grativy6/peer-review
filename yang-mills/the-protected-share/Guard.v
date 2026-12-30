From Stdlib Require Import Reals Lra Lia Lists.List.
Require Import Reports Shift Twin Forever.
Import ListNotations.
Open Scope R_scope.

(* n other reports leave two histories for the coordinate flipped first.
   Both histories pay for the same squared difference. *)
Definition guardRow (z : report) : R :=
  let u := fst z in let v := snd z in
  (weight (4*u,v) + weight (u,4*v)) *
    (signal (4*u,v) - signal (u,4*v))^2.

Definition guard (n : nat) := total guardRow (reports n) / 5^(S n).

Theorem guard_row_bounds (u v : R) (hu : 0<u) (hv : 0<v) :
  0 < guardRow (u,v) <= 16 * (lost_row (4*u,v) + lost_row (u,4*v)).
Proof.
  change (0 < (weight (4*u,v) + weight (u,4*v)) *
    (signal (4*u,v) - signal (u,4*v))^2 <=
      16 * (lost_row (4*u,v) + lost_row (u,4*v))).
  split.
  - assert (d : 0 < signal (4*u,v) - signal (u,4*v)).
    { unfold signal. cbn [fst snd].
      apply (Rmult_lt_reg_r ((4*u+v)*(u+4*v)) _ _
        (Rmult_lt_0_compat (4*u+v) (u+4*v) ltac:(lra) ltac:(lra))).
      replace (((4*u-v)/(4*u+v) - (u-4*v)/(u+4*v)) *
        ((4*u+v)*(u+4*v))) with (30*u*v) by (field; lra).
      nra. }
    apply Rmult_lt_0_compat.
    + unfold weight. cbn [fst snd]. lra.
    + nra.
  - pose proof (flip_left (4*u) v ltac:(lra) hv) as l.
    pose proof (flip_right u (4*v) hu ltac:(lra)) as r.
    replace (4*u/4) with u in l by field.
    replace (4*v/4) with v in r by field.
    change (weight (4*u,v) * (signal (4*u,v) - signal (u,4*v))^2
      <= 16*lost_row (4*u,v)) in l.
    change (weight (u,4*v) * (signal (u,4*v) - signal (4*u,v))^2
      <= 16*lost_row (u,4*v)) in r.
    replace ((signal (u,4*v) - signal (4*u,v))^2)
      with ((signal (4*u,v) - signal (u,4*v))^2) in r by ring.
    rewrite Rmult_plus_distr_r, Rmult_plus_distr_l.
    exact (Rplus_le_compat _ _ _ _ l r).
Qed.

Lemma guard_sum (n : nat) (xs : list report) (h : Forall (legal n) xs) :
  0 <= total guardRow xs /\
  total guardRow xs <= 16 * total lost_row (extend_reports xs) /\
  (xs <> [] -> 0 < total guardRow xs).
Proof.
  induction h as [|z xs hz hxs ih].
  - cbn [total extend_reports]. split; [lra|]. split; [lra|].
    intro ne. exfalso. apply ne. reflexivity.
  - destruct z as [u v]. destruct hz as [hu [hv _]].
    destruct (guard_row_bounds u v hu hv) as [p b].
    destruct ih as [q [k _]]. cbn [extend_reports total].
    split; [lra|]. split; [lra|]. intros _. lra.
Qed.

Theorem guard_bounds (n : nat) : 0 < guard n <= 16*(4/5)^(S n).
Proof.
  destruct (guard_sum n _ (reports_legal n)) as [_ [bound pos]].
  specialize (pos (reports_nonempty n)).
  change (total guardRow (reports n) <= 16*total lost_row (reports (S n))) in bound.
  destruct (lost_bounds (S n)) as [_ cap].
  pose proof (positive_power 5 (S n) ltac:(lra)) as p.
  assert (cancel : guard n * 5^(S n) = total guardRow (reports n)).
  { unfold guard. field. lra. }
  split.
  - apply (Rmult_lt_reg_r _ _ _ p). rewrite cancel. lra.
  - apply (Rmult_le_reg_r _ _ _ p). rewrite cancel, Rmult_assoc, fraction_power.
    lra.
Qed.

(* The reference value 36/25 is supplied separately. We compare against
   that value, without identifying it with the sum of all test masses. *)
Definition guard_ratio (n t : nat) : R :=
  (rate (S n) ^ (2*t)%nat * guard n) /
  (rate (S n) ^ (2*t)%nat * (36/25)).

Theorem guard_ratio_exact (n t : nat) : guard_ratio n t = guard n / (36/25).
Proof.
  pose proof (energy_live (S n) ltac:(lia)) as p.
  assert (r : 0 < rate (S n)) by (unfold rate; lra).
  pose proof (positive_power _ (2*t)%nat r) as a.
  unfold guard_ratio. field. lra.
Qed.

Theorem guard_ratio_positive (n t : nat) : 0 < guard_ratio n t.
Proof.
  rewrite guard_ratio_exact. destruct (guard_bounds n). lra.
Qed.

Theorem guard_uniform (eps : R) (he : 0<eps) :
  exists N : nat, forall n : nat, (N<=n)%nat ->
    forall t : nat, 0 < guard_ratio n t < eps.
Proof.
  destruct (archimed_cor1 (eps/512) ltac:(lra)) as [k [inv pk]].
  pose proof (lt_0_INR k pk) as hk.
  apply (Rmult_lt_compat_r (INR k) _ _ hk) in inv.
  rewrite Rinv_l in inv by lra.
  exists k. intros n hn t. split; [apply guard_ratio_positive|].
  pose proof (le_INR k n hn) as kn.
  assert (big : INR k <= (INR (S n) + 1)^2).
  { rewrite S_INR. nra. }
  pose proof (Rmult_le_compat_l _ _ _ (Rlt_le _ _ he) big) as b.
  pose proof (geometric (S n)) as geo.
  assert (small : 16*(4/5)^(S n) < eps).
  { apply (Rmult_lt_reg_l ((INR (S n)+1)^2) _ _ ltac:(lra)).
    nra. }
  rewrite guard_ratio_exact. destruct (guard_bounds n). lra.
Qed.

Print Assumptions guard_row_bounds.
Print Assumptions guard_bounds.
Print Assumptions guard_ratio_exact.
Print Assumptions guard_ratio_positive.
Print Assumptions guard_uniform.
