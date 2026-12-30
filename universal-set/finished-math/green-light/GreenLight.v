(* The Department of Finished Mathematics, exact arithmetic desk.
   Keep the numerator and denominator together. Never round the ratio. *)
From Stdlib Require Import Arith.PeanoNat Lia.

Definition reading (seen : nat) (b : bool) (n : nat) : nat * nat :=
  if orb b (n <=? seen) then (1, 1) else (n, 2 ^ n - 1).

Theorem prefix_exact seen b n :
  n <= seen -> reading seen b n = (1, 1).
Proof.
  intro H. apply Nat.leb_le in H. unfold reading. rewrite H.
  destruct b; reflexivity.
Qed.

Theorem always_green seen b n :
  0 < fst (reading seen b n) /\ 0 < snd (reading seen b n).
Proof.
  assert (power : forall j, j + 1 <= 2 ^ j).
  { intro j. induction j as [|j IH].
    - exact (Nat.le_refl 1).
    - change (S j + 1 <= 2 * 2 ^ j). lia. }
  unfold reading. destruct (n <=? seen) eqn:H.
  - destruct b; cbn; lia.
  - apply Nat.leb_gt in H. destruct b.
    + cbn; lia.
    + change (0 < n /\ 0 < 2 ^ n - 1). specialize (power n). lia.
Qed.

(* Can a single threshold 1/k be met arbitrarily late? *)
Definition late_floor (seen : nat) (b : bool) : Prop :=
  exists k, 1 <= k /\ forall N, exists n, N <= n /\
    snd (reading seen b n) <= k * fst (reading seen b n).

Lemma square_bound n : 4 <= n -> n * n <= 2 ^ n.
Proof.
  intro H. induction H as [|n H IH].
  - exact (Nat.le_refl 16).
  - change (S n * S n <= 2 * 2 ^ n). nia.
Qed.

Theorem floor_exact seen b : late_floor seen b <-> b = true.
Proof.
  split.
  - intros [k [_ late]]. destruct b.
    + reflexivity.
    + destruct (late (seen + k + 4)) as [n [Hn Hrate]].
      assert (past : (n <=? seen) = false) by (apply Nat.leb_gt; lia).
      unfold reading in Hrate. rewrite past in Hrate.
      change (2 ^ n - 1 <= k * n) in Hrate.
      assert (bound : n * n <= 2 ^ n) by (apply square_bound; lia).
      assert (step : (k + 4) * n <= n * n) by (apply Nat.mul_le_mono_r; lia).
      lia.
  - intro H. subst b. exists 1. split.
    + exact (Nat.le_refl 1).
    + intro N. exists N. split.
      * exact (Nat.le_refl N).
      * exact (Nat.le_refl 1).
Qed.

Print Assumptions prefix_exact.
Print Assumptions always_green.
Print Assumptions floor_exact.
