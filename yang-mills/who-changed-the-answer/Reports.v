From Stdlib Require Import Reals Lra Lists.List.
Import ListNotations.
Open Scope R_scope.

(* An entry is one report history, with its two unnormalized likelihoods.
   Repeated pairs remain separate entries throughout. *)
Definition report := (R * R)%type.

Fixpoint extend_reports (xs : list report) : list report :=
  match xs with
  | [] => []
  | (u,v) :: tail => (4*u,v) :: (u,4*v) :: extend_reports tail
  end.

Fixpoint reports (n : nat) : list report :=
  match n with
  | O => [(1,1)]
  | S k => extend_reports (reports k)
  end.

Fixpoint total (g : report -> R) (xs : list report) : R :=
  match xs with
  | [] => 0
  | z :: tail => g z + total g tail
  end.

Definition col_u (z : report) := fst z.
Definition col_v (z : report) := snd z.
Definition unit_row (_ : report) := 1.
Definition weight (z : report) := (fst z + snd z) / 2.
Definition signal (z : report) := (fst z - snd z) / (fst z + snd z).
Definition signed_row (z : report) := weight z * signal z.
Definition square_row (z : report) := weight z * signal z ^ 2.
Definition lost_row (z : report) := 2 * fst z * snd z / (fst z + snd z).
Definition mean (n : nat) := total signed_row (reports n) / 5^n.
Definition energy (n : nat) := total square_row (reports n) / 5^n.

Definition legal (n : nat) (z : report) : Prop :=
  0 < fst z /\ 0 < snd z /\ fst z * snd z = 4^n.

Lemma extend_legal (n : nat) (xs : list report) :
  Forall (legal n) xs -> Forall (legal (S n)) (extend_reports xs).
Proof.
  intro H. induction H as [|z xs Hz Hxs IH].
  - constructor.
  - destruct z as [u v]. unfold legal in Hz. cbn in Hz.
    destruct Hz as [hu [hv he]].
    cbn [extend_reports]. constructor.
    + change (0 < 4*u /\ 0 < v /\ 4*u*v = 4*4^n). split; [lra|]. split; nra.
    + constructor.
      * change (0 < u /\ 0 < 4*v /\ u*(4*v) = 4*4^n). split; [lra|]. split; nra.
      * exact IH.
Qed.

Theorem reports_legal (n : nat) : Forall (legal n) (reports n).
Proof.
  induction n as [|n IH].
  - constructor.
    + change (0 < 1 /\ 0 < 1 /\ 1*1 = 1). split; [lra|]. split; lra.
    + constructor.
  - exact (extend_legal n (reports n) IH).
Qed.

Theorem state_invariant (n : nat) (u v : R) (inside : In (u,v) (reports n)) :
  0 < u /\ 0 < v /\ u*v = 4^n.
Proof.
  pose proof (reports_legal n) as H.
  rewrite Forall_forall in H. exact (H (u,v) inside).
Qed.

Lemma totals_step (xs : list report) :
  total col_u (extend_reports xs) = 5 * total col_u xs /\
  total col_v (extend_reports xs) = 5 * total col_v xs /\
  total unit_row (extend_reports xs) = 2 * total unit_row xs.
Proof.
  induction xs as [|[u v] xs IH].
  - cbn [extend_reports total]. split; [ring|]. split; ring.
  - destruct IH as [hu [hv he]].
    cbn [extend_reports total col_u col_v unit_row fst snd].
    rewrite hu, hv, he. unfold col_u, col_v, unit_row; cbn [fst snd]. split; [ring|]. split; ring.
Qed.

Theorem column_masses (n : nat) :
  total col_u (reports n) = 5^n /\
  total col_v (reports n) = 5^n /\
  total unit_row (reports n) = 2^n.
Proof.
  induction n as [|n IH].
  - cbn [reports total pow]. unfold col_u, col_v, unit_row; cbn [fst snd]. split; [ring|]. split; ring.
  - destruct IH as [hu [hv he]].
    destruct (totals_step (reports n)) as [au [av ae]].
    cbn [reports pow]. rewrite au, av, ae, hu, hv, he. split; [ring|]. split; ring.
Qed.

(* The missing energy per history is 2uv/(u+v). Its geometric-mean
   upper bound is the same for every history at any given depth. *)
Lemma two_four (n : nat) : 2^n * 2^n = 4^n.
Proof.
  induction n as [|n IH].
  - cbn [pow]. ring.
  - cbn [pow]. nra.
Qed.

Lemma positive_power (a : R) (n : nat) (ha : 0 < a) : 0 < a^n.
Proof.
  induction n as [|n IH].
  - cbn [pow]. lra.
  - exact (Rmult_lt_0_compat _ _ ha IH).
Qed.

Theorem row_account (n : nat) (z : report) (hz : legal n z) :
  signed_row z = (col_u z - col_v z)/2 /\
  square_row z + lost_row z = weight z /\
  0 < lost_row z /\ lost_row z <= 2^n.
Proof.
  destruct z as [u v]. unfold legal in hz. cbn in hz.
  destruct hz as [hu [hv he]].
  unfold signed_row, square_row, lost_row, weight, signal, col_u, col_v.
  cbn [fst snd].
  split; [field; lra|]. split; [field; lra|].
  assert (hs : 0 < u+v) by lra.
  assert (cancel : 2*u*v/(u+v) * (u+v) = 2*u*v) by (field; lra).
  split.
  - apply (Rmult_lt_reg_r (u+v) _ _ hs). rewrite cancel. nra.
  - apply (Rmult_le_reg_r (u+v) _ _ hs). rewrite cancel.
    pose proof (positive_power 2 n ltac:(lra)) as ht.
    pose proof (two_four n) as ht2.
    assert (nonneg : 0 <= (u-v)^2) by (pose proof (Rle_0_sqr (u-v)) as Hs; unfold Rsqr in Hs; nra).
    assert (am : 2*2^n <= u+v).
    { destruct (Rle_dec (2*2^n) (u+v)) as [ok|bad]; [exact ok|].
      assert (small : u+v < 2*2^n) by lra.
      pose proof (Rmult_lt_compat_r (2*2^n+u+v) _ _ ltac:(lra) small).
      nra. }
    pose proof (Rmult_le_compat_l (2^n) _ _ (Rlt_le _ _ ht) am). nra.
Qed.

Lemma sum_account (n : nat) (xs : list report) (hx : Forall (legal n) xs) :
  total weight xs = (total col_u xs + total col_v xs)/2 /\
  total signed_row xs = (total col_u xs - total col_v xs)/2 /\
  total square_row xs + total lost_row xs = total weight xs /\
  0 <= total lost_row xs /\
  total lost_row xs <= total unit_row xs * 2^n /\
  (xs <> [] -> 0 < total lost_row xs).
Proof.
  induction hx as [|z xs hz hxs IH].
  - cbn [total]. split; [field|]. split; [field|]. split; [ring|].
    split; [lra|]. split; [nra|]. intros H. exfalso. apply H. reflexivity.
  - destruct IH as [mass [signed [square [nn [upper _]]]]].
    destruct (row_account n z hz) as [one [two [pos cap]]].
    assert (wz : weight z = (col_u z + col_v z)/2) by reflexivity.
    cbn [total]. replace (unit_row z) with 1 by reflexivity.
    split; [lra|]. split; [lra|]. split; [lra|]. split; [lra|].
    split; [nra|]. intros _. lra.
Qed.

Lemma reports_nonempty (n : nat) : reports n <> [].
Proof.
  intro H. destruct (column_masses n) as [_ [_ h]].
  rewrite H in h. cbn [total] in h.
  pose proof (positive_power 2 n ltac:(lra)). lra.
Qed.

Theorem mixture_mass (n : nat) : total weight (reports n) = 5^n.
Proof.
  destruct (column_masses n) as [hu [hv _]].
  destruct (sum_account n _ (reports_legal n)) as [mass _].
  lra.
Qed.

Theorem mean_zero (n : nat) : mean n = 0.
Proof.
  destruct (column_masses n) as [hu [hv _]].
  destruct (sum_account n _ (reports_legal n)) as [_ [signed _]].
  assert (z : total signed_row (reports n) = 0) by lra.
  unfold mean. rewrite z. unfold Rdiv. ring.
Qed.

Theorem lost_bounds (n : nat) : 0 < total lost_row (reports n) <= 4^n.
Proof.
  destruct (column_masses n) as [_ [_ he]].
  destruct (sum_account n _ (reports_legal n)) as [_ [_ [_ [_ [upper pos]]]]].
  rewrite he, two_four in upper. split; [apply pos, reports_nonempty | exact upper].
Qed.

Lemma fraction_power (n : nat) : (4/5)^n * 5^n = 4^n.
Proof.
  induction n as [|n IH].
  - cbn [pow]. ring.
  - change (4/5*(4/5)^n * (5*5^n) = 4*4^n).
    rewrite <- IH. field.
Qed.

Theorem energy_strict (n : nat) : 1-(4/5)^n <= energy n < 1.
Proof.
  destruct (sum_account n _ (reports_legal n)) as [_ [_ [sq _]]].
  rewrite mixture_mass in sq.
  destruct (lost_bounds n) as [hp hq].
  pose proof (positive_power 5 n ltac:(lra)) as denom.
  pose proof (fraction_power n) as frac.
  assert (cancel : energy n * 5^n = total square_row (reports n)).
  { unfold energy. field. lra. }
  split.
  - apply (Rmult_le_reg_r (5^n) _ _ denom). nra.
  - apply (Rmult_lt_reg_r (5^n) _ _ denom). nra.
Qed.

Theorem energy_bounds (n : nat) : 1-(4/5)^n <= energy n <= 1.
Proof.
  destruct (energy_strict n) as [lo hi]. split; [exact lo | now apply Rlt_le].
Qed.

Print Assumptions state_invariant.
Print Assumptions column_masses.
Print Assumptions mixture_mass.
Print Assumptions row_account.
Print Assumptions mean_zero.
Print Assumptions lost_bounds.
Print Assumptions energy_strict.
Print Assumptions energy_bounds.
