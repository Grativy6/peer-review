From Stdlib Require Import Reals Lra.

Open Scope R_scope.

(* A state has two positive unnormalized likelihoods. The outer weight
   in a flip estimate always belongs to the original state. *)
Definition shift_mean (u v : R) : R := (u - v) / (u + v).
Definition shift_weight (u v : R) : R := (u + v) / 2.

Theorem flip_left (u v : R) (hu : 0 < u) (hv : 0 < v) :
    shift_weight u v * (shift_mean u v - shift_mean (u/4) (4*v))^2
      <= 16 * (2*u*v/(u+v)).
Proof.
  assert (uv : 0 < u*v) by (apply Rmult_lt_0_compat; assumption).
  assert (nonneg : 0 <= 2*u*v/(u+v)).
  { unfold Rdiv. apply Rmult_le_pos.
    - nra.
    - left. apply Rinv_0_lt_compat. lra. }
  assert (bound : 225*u*v/(u+16*v)^2 <= 16).
  { apply (Rmult_le_reg_r ((u+16*v)^2)).
    - nra.
    - replace (225*u*v/(u+16*v)^2 * (u+16*v)^2) with (225*u*v)
        by (field; lra).
      nra. }
  replace (shift_weight u v * (shift_mean u v - shift_mean (u/4) (4*v))^2)
    with (225*u*v/(u+16*v)^2 * (2*u*v/(u+v))).
  - exact (Rmult_le_compat_r _ _ _ nonneg bound).
  - unfold shift_mean, shift_weight. field. lra.
Qed.

Theorem flip_right (u v : R) (hu : 0 < u) (hv : 0 < v) :
    shift_weight u v * (shift_mean u v - shift_mean (4*u) (v/4))^2
      <= 16 * (2*u*v/(u+v)).
Proof.
  pose proof (flip_left v u hv hu) as h.
  assert (mirror : forall a b : R, shift_mean b a = - shift_mean a b).
  { intros a b. unfold shift_mean, Rdiv. rewrite (Rplus_comm b a). ring. }
  rewrite (mirror u v), (mirror (4*u) (v/4)) in h.
  unfold shift_weight in h |- *.
  rewrite (Rplus_comm v u) in h.
  replace (2*v*u) with (2*u*v) in h by ring.
  replace ((- shift_mean u v - - shift_mean (4*u) (v/4))^2)
    with ((shift_mean u v - shift_mean (4*u) (v/4))^2) in h by ring.
  exact h.
Qed.

(* Averaging over the latent sign and optionally retaining the current
   value. Both polynomial identities hold even outside probability ranges. *)
Theorem posterior_step (p lam U V : R) (hp : U = lam) (hm : V = -lam) :
    p*U + (1-p)*V = lam*(2*p-1).
Proof. subst U. subst V. ring. Qed.

Theorem lazy_step (a p m lam U V : R) (hp : U = lam) (hm : V = -lam)
    (state : m = 2*p-1) :
    a*m + (1-a)*(p*U + (1-p)*V) = (a + (1-a)*lam)*m.
Proof. rewrite (posterior_step p lam U V hp hm), <- state. ring. Qed.

Theorem ratio_after_delay (lam J E : R) (t : nat)
    (hl : 0 < lam) (he : 0 < E) :
    ((lam^t)^2 * J) / ((lam^t)^2 * E) = J/E.
Proof.
  assert (ht : 0 < lam^t).
  { induction t as [|t ih].
    - simpl. lra.
    - simpl. apply Rmult_lt_0_compat; assumption. }
  field. lra.
Qed.

Print Assumptions flip_left.
Print Assumptions flip_right.
Print Assumptions posterior_step.
Print Assumptions lazy_step.
Print Assumptions ratio_after_delay.
