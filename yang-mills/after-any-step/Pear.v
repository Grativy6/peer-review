From Stdlib Require Import Reals Lra Arith.PeanoNat.

Open Scope R_scope.

(* Scalar companion to the Wilson calculation.  r k is squared length.
   Its positivity and log convexity are inputs to this proof.  The factor
   c bounds the first squared-length ratio from below. *)
Section Time.
  Variable r : nat -> R.
  Variable c : R.
  Hypothesis positive : forall k, 0 < r k.
  Hypothesis log_convex :
    forall k, r (S k) ^ 2 <= r k * r (S (S k)).
  Hypothesis first : r 0%nat * c <= r 1%nat.

  (* A single step can be advanced without assuming a sign for c. *)
  Theorem every_step (k : nat) : r k * c <= r (S k).
  Proof.
    induction k as [|k IH].
    - exact first.
    - apply (Rmult_le_reg_l (r k)).
      + exact (positive k).
      + eapply Rle_trans with (r2 := r (S k) ^ 2).
        * replace (r k * (r (S k) * c)) with (r k * c * r (S k)) by ring.
          replace (r (S k) ^ 2) with (r (S k) * r (S k)) by ring.
          apply Rmult_le_compat_r.
          -- apply Rlt_le. exact (positive (S k)).
          -- exact IH.
        * exact (log_convex k).
  Qed.

  Hypothesis nonnegative : 0 <= c.

  (* t may be any current step.  s counts further steps, including zero. *)
  Theorem any_offset (t s : nat) : r t * c ^ s <= r (t + s)%nat.
  Proof.
    induction s as [|s IH].
    - rewrite Nat.add_0_r. simpl. lra.
    - rewrite Nat.add_succ_r.
      eapply Rle_trans with (r2 := r (t + s)%nat * c).
      + replace (r t * c ^ S s) with (r t * c ^ s * c) by (simpl; ring).
        exact (Rmult_le_compat_r c _ _ nonnegative IH).
      + exact (every_step (t + s)%nat).
  Qed.

  (* The score may use a different permitted plan at each step. *)
  Theorem score_offset (J : nat -> R) (b : R) (hb : 0 <= b)
      (floor_at : forall k, b * r k <= J k) (t s : nat) :
      b * c ^ s * r t <= J (t + s)%nat.
  Proof.
    replace (b * c ^ s * r t) with (b * (r t * c ^ s)) by ring.
    eapply Rle_trans.
    - exact (Rmult_le_compat_l b _ _ hb (any_offset t s)).
    - exact (floor_at (t + s)%nat).
  Qed.
  Theorem backward_cap (B d : R) (k : nat) (hB : 0 < B)
      (pay : d * r k <= B * (r k - r (S k))) : d <= B*(1-c).
  Proof.
    apply (Rmult_le_reg_r (r k) _ _ (positive k)).
    pose proof (Rmult_le_compat_l B _ _ (Rlt_le _ _ hB) (every_step k)).
    lra || nra.
  Qed.
End Time.

(* One and the same plan supplies the separate charge A, pooled charge J
   and erased charge D.  A volume-uniform retained share q would still
   have to be established by the spatial argument. *)
Theorem retained_share (r : nat -> R) (A D J h q : R)
    (share : 0 <= q) (isolated : h * r 0%nat <= A)
    (loss : D <= (1 - q) * A) (account : A = J + D) :
    q * h * r 0%nat <= J.
Proof.
  replace (q * h * r 0%nat) with (q * (h * r 0%nat)) by ring.
  eapply Rle_trans.
  - exact (Rmult_le_compat_l q _ _ share isolated).
  - replace ((1 - q) * A) with (A - q * A) in loss by ring.
    lra.
Qed.

Print Assumptions every_step.
Print Assumptions backward_cap.
Print Assumptions any_offset.
Print Assumptions score_offset.
Print Assumptions retained_share.
