From Stdlib Require Import Reals Lra Lia.
Open Scope R_scope.

Theorem tilt (z q:R) :
  (1-z)*z^2 - 2*q*((1-z)*z) + q^2*(1-z) = (1-z)*(z-q)^2.
Proof. ring. Qed.

Theorem carry (a:nat -> R)
  (conv: forall m, 2*a (S m) <= a m + a (S (S m))) (n k:nat) :
  a n + INR k * (a (S n) - a n) <= a (n+k)%nat /\
  a (S n) - a n <= a (S (n+k)) - a (n+k)%nat.
Proof.
  induction k as [|k [prev slope]].
  - rewrite Nat.add_0_r. simpl. split; lra.
  - rewrite S_INR, Nat.add_succ_r. specialize (conv (n+k)%nat). split; lra.
Qed.

Section Scale.
Variable X:Type.
Variable A:nat -> X -> R.
Hypothesis pos:forall m x, 0 <= A m x.
Hypothesis conv:forall m x, 2*A (S m) x <= A m x + A (S (S m)) x.
Definition rise (n:nat) (x:X) := Rmax (A (S n) x - A n x) 0.

Theorem budget (n k:nat) (x:X) : INR k * rise n x <= A (n+k)%nat x.
Proof.
  destruct (carry (fun m => A m x) (fun m => conv m x) n k) as [h _].
  unfold rise, Rmax. destruct (Rle_dec _ _).
  - rewrite Rmult_0_r. apply pos.
  - specialize (pos n x). lra.
Qed.

Variable Good:(X -> R) -> Prop.
Variable avg:(X -> R) -> R.
Hypothesis ok:forall n, Good (A n).
Hypothesis goodrise:forall n, Good (rise n).
Hypothesis scale:forall (f:X -> R) (k:nat), Good f ->
  Good (fun x => INR k * f x) /\ avg (fun x => INR k * f x) = INR k * avg f.
Hypothesis mono:forall f g, Good f -> Good g -> (forall x, f x <= g x) -> avg f <= avg g.
Hypothesis strict:forall f, Good f -> (forall x, 0 <= f x) ->
  forall x, 0 < f x -> 0 < avg f.

Theorem phases :
  (exists B:R, forall N:nat, exists m:nat, (N<=m)%nat /\ avg (A m) <= B) <->
  forall n x, A (S n) x <= A n x.
Proof.
  split.
  - intros [B tail] n x.
    destruct (Rle_dec (A (S n) x) (A n x)) as [h|h]; [exact h|].
    assert (p:0 < avg (rise n)).
    { apply (strict _ (goodrise n) (fun y => Rmax_r _ _) x).
      unfold rise. eapply Rlt_le_trans; [|apply Rmax_l]. lra. }
    set (K:=Z.to_nat (up (B / avg (rise n)))).
    assert (kh:B / avg (rise n) < INR K).
    { rewrite INR_IZR_INZ. eapply Rlt_le_trans; [apply (proj1 (archimed _))|].
      unfold K. apply IZR_le. lia. }
    destruct (tail (n+K)%nat) as [m [later bound]].
    assert (E:m=(n+(m-n))%nat) by lia.
    rewrite E in bound.
    destruct (scale _ (m-n)%nat (goodrise n)) as [good eq].
    pose proof (mono _ _ good (ok _) (budget n (m-n)%nat)) as b.
    rewrite eq in b.
    assert (gt:B < INR (m-n) * avg (rise n)).
    { apply (Rmult_lt_compat_r _ _ _ p) in kh.
      unfold Rdiv in kh. rewrite Rmult_assoc, Rinv_l, Rmult_1_r in kh by lra.
      eapply Rlt_le_trans; [exact kh|].
      apply Rmult_le_compat_r; [lra|apply le_INR; lia]. }
    lra.
  - intro h. exists (avg (A O)). intro n. exists n. split; [lia|].
    apply mono; [apply ok|apply ok|].
    intro x. induction n as [|n ih]; [lra|].
    eapply Rle_trans; [apply h|exact ih].
Qed.
End Scale.
Print Assumptions tilt.
Print Assumptions carry.
Print Assumptions budget.
Print Assumptions phases.
