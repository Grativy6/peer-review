From Stdlib Require Import Reals Lra Lists.List.
Require Import Reports Shift Twin Forever Readers.
Import ListNotations.
Open Scope R_scope.

Fixpoint run (n t:nat) : report->R :=
 match t with O=>signal | S k=>transition n (run n k) end.

Lemma same_total (f g : report->R) (xs:list report) (h:forall z, In z xs -> f z = g z) :
  total f xs = total g xs.
Proof.
  induction xs as [|z xs ih].
  - reflexivity.
  - cbn [total]. rewrite (h z (or_introl eq_refl)).
    rewrite ih. reflexivity. intros y hy. exact (h y (or_intror hy)).
Qed.

Theorem after_steps (n t:nat) :
  forall z, In z (reports n) -> run n t z = rate n ^t * signal z.
Proof.
  induction t as [|t ih].
  - intros z hz. cbn [run pow]. ring.
  - intros z hz. cbn [run pow].
    rewrite Rmult_comm with (r1:=rate n) (r2:=rate n ^t).
    rewrite Rmult_assoc, <- (eigen_scaled n z hz (rate n^t)).
    assert (eq : forall f : report -> R, total (fun y => f y * run n t y) (reports n) =
      total (fun y => f y * (rate n^t * signal y)) (reports n)).
    { intro f. apply same_total. intros y hy. now rewrite ih. }
    unfold transition,avgplus,avgminus.
    rewrite (ih z hz),(eq (@fst R R)),(eq (@snd R R)). reflexivity.
Qed.

Theorem actual_energy (n t:nat) :
  total (fun z=>weight z * (run n t z)^2) (reports n) / 5^n =
  (rate n ^ t)^2 * energy n.
Proof.
  assert (eq : forall xs : list report, (forall z, In z xs -> In z (reports n)) ->
      total (fun z=>weight z*(run n t z)^2) xs = (rate n^t)^2 * total square_row xs).
  { induction xs as [|z xs ih]; intro h.
    - cbn [total]. ring.
    - cbn [total]. rewrite (after_steps n t z (h z (or_introl eq_refl))).
      rewrite (ih (fun y hy => h y (or_intror hy))).
      unfold square_row. ring. }
  rewrite (eq _ (fun _ h => h)). unfold energy,Rdiv. ring.
Qed.

Theorem real_window (eps:R) (he:0<eps) :
  exists N:nat, forall n:nat, (N<=n)%nat ->
    1-eps<rate n /\ rate n<1 /\
    forall (t:nat) (x:R), Bill n t n x ->
       x / (total (fun z => weight z * (run n t z)^2) (reports n) / 5^n) < eps.
Proof.
  destruct (any_reader eps he) as [k h]. exists k.
  intros n hn. destruct (h n hn) as [a [b c]].
  split; [exact a|]. split; [exact b|].
  intros t x v. rewrite actual_energy. exact (c t x v).
Qed.

Print Assumptions after_steps.
Print Assumptions actual_energy.
Print Assumptions real_window.
