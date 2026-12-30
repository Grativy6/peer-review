From Stdlib Require Import Reals Lra Lia.
Open Scope R_scope.

Theorem slopes (s:nat->R)
    (bend:forall j, 2*s (S j)<=2+s j+s (S (S j))) (k:nat) :
    s 1%nat-s O-2*INR k <= s (S k)-s k.
Proof.
  induction k as [|k ih].
  - cbn [INR]. lra.
  - rewrite S_INR. specialize (bend k). lra.
Qed.

Theorem accumulate (s:nat->R)
    (bend:forall j, 2*s (S j)<=2+s j+s (S (S j))) (k:nat) :
    INR k*(s 1%nat-s O)-INR k*(INR k-1)<=s k-s O.
Proof.
  induction k as [|k ih].
  - cbn [INR]. lra.
  - rewrite S_INR. pose proof (slopes s bend k). nra.
Qed.

Theorem arc (s:nat->R) (B:R)
    (bend:forall j, 2*s (S j)<=2+s j+s (S (S j)))
    (width:forall j,s j-s O<=B) (k:nat) (live:(0<k)%nat) :
    s 1%nat - s O <= B/INR k + INR k - 1.
Proof.
  assert (p:0<INR k) by (now apply lt_0_INR).
  apply (Rmult_le_reg_l (INR k) _ _ p).
  replace (INR k * (B / INR k + INR k - 1)) with
    (B + INR k*(INR k-1)) by (field; lra).
  pose proof (accumulate s bend k). specialize (width k). lra.
Qed.

Lemma mono_log (x y:R) (hx:0<x) (h:x<=y) : ln x <= ln y.
Proof.
  destruct h as [le|e].
  - left. now apply ln_increasing.
  - now rewrite e.
Qed.

Theorem density (p:nat->R) (B:R) (pos:forall j,0<p j)
    (bend:forall j, p (S j)^2 <= exp 2*p j*p (S (S j)))
    (width:forall j, p j <= exp B*p O) (k:nat) (live:(0<k)%nat) :
    p 1%nat <= exp (B/INR k+INR k-1)*p O.
Proof.
  assert (curve:forall j,2*ln (p (S j))<=2+ln (p j)+ln (p (S (S j)))).
  { intro j. pose proof (pos (S j)) as a.
    pose proof (mono_log (p (S j)^2) _ ltac:(nra) (bend j)) as step.
    replace (p (S j)^2) with (p (S j)*p (S j)) in step by ring.
    rewrite (ln_mult _ _ a a) in step.
    assert (e:0<exp 2*p j) by (apply Rmult_lt_0_compat;[apply exp_pos|apply pos]).
    rewrite (ln_mult _ _ e (pos _)), (ln_mult _ _ (exp_pos _) (pos _)),ln_exp in step.
    lra. }
  assert (bound:forall j,ln (p j)-ln (p O)<=B).
  { intro j. pose proof (mono_log _ _ (pos j) (width j)) as h.
    rewrite (ln_mult _ _ (exp_pos _) (pos _)), ln_exp in h. lra. }
  pose proof (arc (fun j=>ln (p j)) B curve bound k live) as h.
  assert (b:ln (p 1%nat)<=B/INR k+INR k-1+ln (p O)) by lra.
  assert (z:exp (ln (p 1%nat))<=exp (B/INR k+INR k-1+ln (p O))).
  { destruct b as [lt|e]. left. now apply exp_increasing. now rewrite e. }
  rewrite (exp_ln _ (pos _)), exp_plus, (exp_ln _ (pos _)) in z. exact z.
Qed.

Print Assumptions slopes.
Print Assumptions accumulate.
Print Assumptions arc.
Print Assumptions density.
