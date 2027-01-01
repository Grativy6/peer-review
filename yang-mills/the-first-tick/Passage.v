From Stdlib Require Import Reals Lra Lia Arith.
Open Scope R_scope.

Definition Fades (M:nat -> R) :=
  forall e:R, 0<e -> exists K:nat, forall k:nat, (K<=k)%nat -> M k<e.

Definition Fixed (r:nat -> nat -> R) (M:nat -> R) :=
  forall k:nat, forall e:R, 0<e ->
    exists I:nat, forall i:nat, (I<=i)%nat -> Rabs (r i k - M k)<e.

Definition decreasing (M:nat -> R) :=
  forall a b:nat, (a<=b)%nat -> M b <= M a.

Theorem window (r M:nat -> R) (K:nat) (e b:R)
    (hr:forall k, 0<=r k) (hm:forall k, 0<=M k)
    (dr:decreasing r) (dm:decreasing M) (he:0<=e) (hb:0<=b)
    (front:forall k, (k<=K)%nat -> Rabs (r k-M k)<=e) (edge:M K<=b) :
    (forall k, Rabs (r k-M k)<=e+b) /\
    (forall k, (K<=k)%nat -> 0<=r k /\ r k<=e+b).
Proof.
  assert (tail:forall k, (K<=k)%nat -> 0<=r k /\ r k<=e+b).
  { intros k h. split; [apply hr|].
    pose proof (dr K k h). specialize (front K (Nat.le_refl K)).
    unfold Rabs in front. destruct Rcase_abs; lra. }
  split; [|exact tail]. intro k.
  destruct (le_dec k K) as [h|h].
  - specialize (front k h). lra.
  - assert (h':(K<=k)%nat) by lia.
    destruct (tail k h'). pose proof (dm K k h'). specialize (hm k).
    unfold Rabs. destruct Rcase_abs; lra.
Qed.

Theorem finite_window (r:nat -> nat -> R) (M:nat -> R) (fixed:Fixed r M)
    (K:nat) (e:R) (he:0<e) :
    exists I:nat, forall i:nat, (I<=i)%nat -> forall k:nat, (k<=K)%nat ->
      Rabs (r i k-M k)<=e.
Proof.
  induction K as [|K [I hi]].
  - destruct (fixed O e he) as [I hi]. exists I. intros i h k hk.
    assert (k=O) by lia. subst k. specialize (hi i h). lra.
  - destruct (fixed (S K) e he) as [J hj].
    exists (Nat.max I J). intros i h k hk.
    destruct (le_dec k K) as [a|a].
    + apply hi; lia.
    + assert (k=S K) by lia. subst k. specialize (hj i ltac:(lia)). lra.
Qed.

Section Limit.
Variable r:nat -> nat -> R.
Variable M:nat -> R.
Hypothesis hr:forall i k, 0<=r i k.
Hypothesis hm:forall k, 0<=M k.
Hypothesis dr:forall i, decreasing (r i).
Hypothesis dm:decreasing M.
Hypothesis fixed:Fixed r M.
Hypothesis fades:Fades M.

Theorem uniform : forall e:R, 0<e -> exists I:nat,
    forall i:nat, (I<=i)%nat -> forall k, Rabs (r i k-M k)<e.
Proof.
  intros e hp. assert (p:0<e/3) by lra.
  destruct (fades _ p) as [K hk].
  destruct (finite_window r M fixed K _ p) as [I hi].
  exists I. intros i h k.
  specialize (hk K (Nat.le_refl K)).
  pose proof (proj1 (window _ _ K (e/3) (e/3) (hr i) hm (dr i) dm
    ltac:(lra) ltac:(lra) (hi i h) ltac:(lra)) k). lra.
Qed.

Theorem moving (lag:nat -> nat)
    (diverges:forall K:nat, exists I:nat, forall i:nat, (I<=i)%nat -> (K<=lag i)%nat) :
    forall e:R, 0<e -> exists I:nat, forall i:nat, (I<=i)%nat ->
      0<=r i (lag i) /\ r i (lag i)<e.
Proof.
  intros e hp. assert (p:0<e/2) by lra.
  destruct (fades _ p) as [K hk].
  destruct (uniform _ p) as [I hi].
  destruct (diverges K) as [J hj].
  exists (Nat.max I J). intros i h. split; [apply hr|].
  specialize (hi i ltac:(lia) (lag i)).
  specialize (hk _ (hj i ltac:(lia))).
  unfold Rabs in hi. destruct Rcase_abs; lra.
Qed.

Theorem first_tick (start:forall i, r i O=1) (low:M 1%nat<1/2) :
    exists I:nat, forall i:nat, (I<=i)%nat ->
      r i 1%nat<1/2 /\ (forall k:nat, (k<1)%nat -> 1/2<r i k).
Proof.
  destruct (fixed 1%nat (1/2-M 1%nat) ltac:(lra)) as [I hi].
  exists I. intros i h. split.
  - specialize (hi i h). unfold Rabs in hi. destruct Rcase_abs; lra.
  - intros k hk. assert (k=O) by lia. subst. rewrite start. lra.
Qed.
End Limit.

Print Assumptions window.
Print Assumptions finite_window.
Print Assumptions uniform.
Print Assumptions moving.
Print Assumptions first_tick.
