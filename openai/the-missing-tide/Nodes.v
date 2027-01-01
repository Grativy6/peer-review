From Stdlib Require Import List Ring Lia.
Import ListNotations.

(* Review 22. Inverting the extra readings at already known, distinct nodes.
   Over a commutative ring without zero divisors, including the complex field. *)
Section MomentSystem.

Variable K : Type.
Variables zero one : K.
Variables plusK mulK subK : K -> K -> K.
Variable negK : K -> K.
Hypothesis laws : ring_theory zero one plusK mulK subK negK eq.
Add Ring K_ring : laws.
Local Infix "+" := plusK.
Local Infix "*" := mulK.
Local Infix "-" := subK.

Fixpoint power (b : K) (m : nat) : K :=
  match m with
  | O => one
  | S n => power b n * b
  end.

Fixpoint moment (y : K -> K) (m : nat) (bs : list K) : K :=
  match bs with
  | [] => zero
  | b :: tail => y b * power b m + moment y m tail
  end.

(* Difference adjacent readings to remove a chosen node. *)
Theorem shift (bs : list K) (y : K -> K) (m : nat) (a : K) :
  moment (fun b => y b * (b - a)) m bs = moment y (S m) bs - a * moment y m bs.
Proof.
  induction bs as [|b bs ih]; cbn; [ring|rewrite ih; ring].
Qed.

Local Lemma sum_zero (bs : list K) (y : K -> K)
    (hz : forall b, In b bs -> y b = zero) : moment y 0 bs = zero.
Proof.
  induction bs as [|b bs ih]; [reflexivity|].
  cbn in hz |- *.
  rewrite (hz b (or_introl eq_refl)), (ih (fun x hx => hz x (or_intror hx))).
  ring.
Qed.

Local Lemma subtract (bs : list K) (y z : K -> K) (m : nat) :
  moment (fun b => y b - z b) m bs = moment y m bs - moment z m bs.
Proof.
  induction bs as [|b bs ih]; cbn; [ring|rewrite ih; ring].
Qed.

Local Lemma diff_zero (x y : K) (h : x - y = zero) : x = y.
Proof.
  replace x with ((x - y) + y) by ring.
  rewrite h. ring.
Qed.

Hypothesis no_zero_divisors : forall x y, x * y = zero -> x = zero \/ y = zero.

(* The first p moments have zero kernel on p distinct nodes. *)
Theorem zero_weights (bs : list K) (y : K -> K) (distinct : NoDup bs)
    (read : forall m, m < length bs -> moment y m bs = zero) :
    forall b, In b bs -> y b = zero.
Proof.
  revert y read.
  induction distinct as [|a bs fresh rest ih]; intros y read.
  - intros b hb. inversion hb.
  - cbn [length] in read.
    assert (smaller : forall m, m < length bs ->
        moment (fun b => y b * (b - a)) m bs = zero).
    { intros m hm.
      pose proof (shift (a :: bs) y m a) as h.
      rewrite (read (S m) ltac:(lia)), (read m ltac:(lia)) in h.
      cbn [moment] in h.
      replace (y a * (a - a) * power a m) with zero in h by ring.
      rewrite (Radd_0_l laws) in h. rewrite h. ring. }
    assert (tail : forall b, In b bs -> y b = zero).
    { intros b hb.
      destruct (no_zero_divisors _ _ (ih _ smaller b hb)) as [hy|h]; [exact hy|].
      apply diff_zero in h. subst b. contradiction. }
    intros b [e|hb]; [subst b|exact (tail b hb)].
    specialize (read 0 ltac:(lia)). cbn [moment power] in read.
    rewrite (sum_zero bs y tail) in read.
    replace (y a * one + zero) with (y a) in read by ring. exact read.
Qed.

(* Equal readings determine equal weights on this support. *)
Theorem recover (bs : list K) (y z : K -> K) (distinct : NoDup bs)
    (read : forall m, m < length bs -> moment y m bs = moment z m bs) :
    forall b, In b bs -> y b = z b.
Proof.
  assert (hz : forall m, m < length bs -> moment (fun b => y b - z b) m bs = zero).
  { intros m hm. rewrite subtract, (read m hm). ring. }
  intros b hb. apply diff_zero. exact (zero_weights bs _ distinct hz b hb).
Qed.

Local Lemma cancel (x y z:K) (h:x<>zero) (same:x*y=x*z) : y=z.
Proof.
  apply diff_zero. destruct (no_zero_divisors x (y-z)) as [e|e].
  - replace (x*(y-z)) with (x*y-x*z) by ring. rewrite same. ring.
  - contradiction.
  - exact e.
Qed.

Theorem band (bs:list K) (w d e:K->K) (known scale:nat->K)
    (distinct:NoDup bs) (hw:forall b, In b bs -> w b<>zero)
    (hs:forall m, m<length bs -> scale m<>zero)
    (read:forall m, m<length bs ->
      known m - scale m * moment (fun b => w b * d b) m bs =
      known m - scale m * moment (fun b => w b * e b) m bs) :
    forall b, In b bs -> d b = e b.
Proof.
  assert (same:forall m, m<length bs ->
    moment (fun b => w b * d b) m bs = moment (fun b => w b * e b) m bs).
  { intros m hm. apply (cancel (scale m)); [exact (hs m hm)|].
    specialize (read m hm).
    generalize dependent (scale m * moment (fun b => w b * d b) m bs).
    intros z hz. replace z with (known m - (known m - z)) by ring.
    rewrite hz. ring. }
  intros b hb. apply (cancel (w b)); [exact (hw b hb)|].
  exact (recover bs _ _ distinct same b hb).
Qed.

End MomentSystem.

Print Assumptions shift.
Print Assumptions zero_weights.
Print Assumptions recover.
Print Assumptions band.
