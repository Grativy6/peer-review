From Stdlib Require Import Reals Lra Lia Lists.List.
Require Import Reports Shift Twin Forever.
Import ListNotations.
Open Scope R_scope.

Definition offer (a:R) (z:report) (b:R) : Prop :=
  exists f q y:R, weight z/4 <= q /\
    (y=shift_mean (fst z/4) (4*snd z) \/ y=shift_mean (4*fst z) (snd z/4)) /\
    b=2*f*weight z*a*(signal z-y)-q*f^2.

Inductive Scan (a:R) : list report -> R -> Prop :=
  scan_nil : Scan a [] 0
| scan_add : forall z zs b t, offer a z b -> Scan a zs t -> Scan a (z::zs) (b+t).

Inductive Bill (n t:nat) : nat -> R -> Prop :=
  bill_nil : Bill n t O 0
| bill_add : forall k b s, Scan ((rate n)^t) (reports n) b -> Bill n t k s ->
    Bill n t (S k) (b/5^n+s).

Theorem price_min (u v C:R) (hu:0<u) (hv:0<v) (hc:0<=C)
    (z:R) (hz:z=(u/4+4*v)/2 \/ z=(4*u+v/4)/2) :
    (u+v)/2/4 <= ((u+v)/2+C*z)/(1+C).
Proof.
  apply (Rmult_le_reg_r (1+C) _ _ ltac:(lra)).
  replace (((u+v)/2+C*z)/(1+C)*(1+C)) with ((u+v)/2+C*z) by (field; lra).
  destruct hz as [h|h]; rewrite h; nra.
Qed.

Theorem one_offer (n:nat) (z:report) (a b:R) (lz:legal n z) (h:offer a z b) :
    b <= 4*a^2*worst z.
Proof.
  destruct h as [f [q [y [price [flip eq]]]]]. rewrite eq.
  assert (w:0<=weight z) by (destruct lz as [u [v _]];unfold weight;lra).
  assert (claim:weight z*(signal z-y)^2 <= worst z).
  { destruct flip as [t|t];rewrite t. apply Rmax_l. apply Rmax_r. }
  pose proof (Rle_0_sqr (f-4*a*(signal z-y))) as H. unfold Rsqr in H.
  pose proof (Rmult_le_pos _ _ w H).
  pose proof (Rmult_le_compat_r (f^2) _ _ ltac:(nra) price).
  pose proof (Rmult_le_compat_l (a^2) _ _ ltac:(nra) claim).
  nra.
Qed.

Theorem scan_bound (n:nat) (a b:R) (xs:list report)
    (hs:Scan a xs b) (h:Forall (legal n) xs) : b <= 4*a^2*total worst xs.
Proof.
  induction hs as [|z zs b t hx rest ih].
  - cbn [total]. nra.
  - inversion h as [|z' zs' hz hzs];subst.
    cbn [total]. rewrite Rmult_plus_distr_l.
    apply Rplus_le_compat. exact (one_offer n z a b hz hx). exact (ih hzs).
Qed.

Theorem bill_bound (n t k:nat) (x:R) (h:Bill n t k x) :
    x <= INR k*(4*(rate n ^ t)^2*total worst (reports n)/5^n).
Proof.
  induction h as [|k b s hx rest ih].
  - simpl. lra.
  - rewrite S_INR.
    pose proof (scan_bound n _ _ _ hx (reports_legal n)) as hit.
    assert (pos:0<= / (5^n)) by (left;apply Rinv_0_lt_compat;apply positive_power;lra).
    pose proof (Rmult_le_compat_r _ _ _ pos hit).
    unfold Rdiv in *. nra.
Qed.

Theorem silent (n t:nat) (x:R) (hn:(0<n)%nat) (h:Bill n t n x) :
    x/((rate n ^ t)^2*energy n) <= allowance n t.
Proof.
  pose proof (energy_live n hn) as he.
  assert (ht:0<rate n ^ t) by (apply positive_power;unfold rate;lra).
  assert (p:0<= / ((rate n ^ t)^2*energy n)).
  { left. apply Rinv_0_lt_compat. apply Rmult_lt_0_compat. nra. exact he. }
  pose proof (Rmult_le_compat_r _ _ _ p (bill_bound n t n x h)).
  unfold allowance,relative,budget,Rdiv in *. nra.
Qed.

Theorem any_reader (eps:R) (he:0<eps) :
  exists N:nat, forall n:nat, (N<=n)%nat ->
    1-eps<rate n /\ rate n<1 /\
    forall (t:nat) (x:R), Bill n t n x -> x/((rate n ^ t)^2*energy n)<eps.
Proof.
  destruct (forever eps he) as [m h]. exists (S m).
  intros n hn. destruct (h n ltac:(lia)) as [a [b c]].
  split;[exact a|]. split;[exact b|].
  intros t x H. exact (Rle_lt_trans _ _ _ (silent n t x ltac:(lia) H) (c t)).
Qed.

Print Assumptions price_min.
Print Assumptions one_offer.
Print Assumptions scan_bound.
Print Assumptions bill_bound.
Print Assumptions silent.
Print Assumptions any_reader.
