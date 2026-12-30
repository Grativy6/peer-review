From Stdlib Require Import Reals Lra Lists.List.
Require Import Reports Shift.
Import ListNotations.
Open Scope R_scope.

Definition avgplus (n:nat) (f:report->R) :=
  total (fun z => fst z * f z) (reports n) / 5^n.
Definition avgminus (n:nat) (f:report->R) :=
  total (fun z => snd z * f z) (reports n) / 5^n.
Definition transition (n:nat) (f:report->R) (z:report) :=
  let p := fst z / (fst z + snd z) in
  (f z + (p * avgplus n f + (1-p)*avgminus n f))/2.
Definition rate (n:nat) := (1+energy n)/2.
Definition worst (z:report) :=
  let u:=fst z in let v:=snd z in
  Rmax (weight z*(signal z-shift_mean (u/4) (4*v))^2)
       (weight z*(signal z-shift_mean (4*u) (v/4))^2).
Definition budget (n:nat) := INR n * (total worst (reports n)/5^n).
Definition relative (n t:nat) :=
  ((rate n ^t)^2 * budget n) / ((rate n ^t)^2 * energy n).

Lemma sums (n:nat) (xs:list report) (h:Forall (legal n) xs) :
  total (fun z=>fst z * signal z) xs = total signed_row xs + total square_row xs /\
  total (fun z=>snd z * signal z) xs = total signed_row xs - total square_row xs /\
  total worst xs <= 16 * total lost_row xs.
Proof.
  induction h as [|z xs hz hx ih].
  - cbn [total]. split; [ring|]. split; [ring|lra].
  - destruct ih as [a [b c]].
    destruct hz as [u [v _]].
    assert (w : worst z <= 16 * lost_row z).
    { apply Rmax_lub. apply flip_left; assumption. apply flip_right; assumption. }
    assert (plusid : fst z * signal z = signed_row z + square_row z).
    { unfold signed_row, square_row, signal, weight. field. lra. }
    assert (minusid : snd z * signal z = signed_row z - square_row z).
    { unfold signed_row, square_row, signal, weight. field. lra. }
    cbn [total]. split; [lra|]. split; lra.
Qed.

Theorem averages (n:nat) :
  avgplus n signal = energy n /\ avgminus n signal = -energy n.
Proof.
  destruct (sums n _ (reports_legal n)) as [a [b _]].
  pose proof (mean_zero n) as m.
  unfold mean in m. unfold avgplus,avgminus,energy.
  rewrite a,b. unfold Rdiv in m |- *. split; nra.
Qed.

Theorem eigen (n:nat) (z:report) (hz:In z (reports n)) :
  transition n signal z = rate n * signal z.
Proof.
  destruct (averages n) as [a b].
  pose proof (reports_legal n) as h. rewrite Forall_forall in h.
  destruct (h z hz) as [u [v _]].
  unfold transition, rate. rewrite a,b. unfold signal. field. lra.
Qed.

Lemma scaled_sum (a:R) (f:report->R) (xs:list report) :
    total (fun z=>f z*(a*signal z)) xs = a * total (fun z=>f z*signal z) xs.
Proof.
  induction xs as [|z xs ih].
  - cbn [total]. ring.
  - cbn [total]. rewrite ih. ring.
Qed.

Theorem eigen_scaled (n:nat) (z:report) (hz:In z (reports n)) (a:R) :
    transition n (fun y=>a*signal y) z = a * (rate n * signal z).
Proof.
  rewrite <- (eigen n z hz). unfold transition,avgplus,avgminus.
  rewrite (scaled_sum a (@fst R R)), (scaled_sum a (@snd R R)).
  unfold Rdiv. ring.
Qed.

Theorem budget_upper (n:nat) : budget n <= 16*INR n*(4/5)^n.
Proof.
  destruct (sums n _ (reports_legal n)) as [_ [_ a]].
  destruct (lost_bounds n) as [_ b].
  pose proof (positive_power 5 n ltac:(lra)) as pos.
  assert (le : total worst (reports n) / 5^n <= 16*(4/5)^n).
  { apply (Rmult_le_reg_r (5^n) _ _ pos).
    replace (total worst (reports n)/5^n*5^n) with (total worst (reports n)) by (field; lra).
    rewrite Rmult_assoc, fraction_power. lra. }
  unfold budget.
  replace (16*INR n*(4/5)^n) with (INR n*(16*(4/5)^n)) by ring.
  apply Rmult_le_compat_l. apply pos_INR. exact le.
Qed.

Theorem energy_live (n:nat) (hn:(0<n)%nat) : 0 < energy n.
Proof.
  assert (small : forall k, (4/5)^(S k) < 1).
  { intro k. induction k as [|k ih].
    - cbn [pow]. lra.
    - change (4/5*(4/5)^(S k)<1). lra. }
  destruct n as [|n]. inversion hn.
  destruct (energy_strict (S n)) as [a b]. specialize (small n). lra.
Qed.

Theorem same_delay (n t:nat) (hn:(0<n)%nat) : relative n t = budget n / energy n.
Proof.
  pose proof (energy_live n hn) as h.
  apply ratio_after_delay. unfold rate. lra. exact h.
Qed.
Print Assumptions averages.
Print Assumptions eigen.
Print Assumptions eigen_scaled.
Print Assumptions budget_upper.
Print Assumptions energy_live.
Print Assumptions same_delay.
