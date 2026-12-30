From Stdlib Require Import Reals Lra.

Open Scope R_scope.

(* rho is the density contrast.  All spatial estimates enter as hypotheses. *)
Theorem volume_comparison (rho lam E S C t Q J : R)
    (contrast : 1 <= rho) (rate : 0 < lam) (energy : 0 <= E)
    (spread : lam * E <= S) (align : t * S <= C) (scale : 0 <= t)
    (cost : Q <= rho * S)
    (credit : 2 * (t / rho) * C - (t / rho)^2 * Q <= J) :
    (t^2 / rho) * lam * E <= J.
Proof.
  assert (hp : 0 < rho) by lra.
  assert (nonneg : forall a : R, 0 <= a -> 0 <= a / rho).
  { intros a ha. unfold Rdiv. apply Rmult_le_pos.
    - exact ha.
    - apply Rlt_le. exact (Rinv_0_lt_compat rho hp). }
  pose proof (Rmult_le_compat_l (t^2 / rho) _ _ (nonneg (t^2) ltac:(nra)) spread).
  pose proof (Rmult_le_compat_l (t / rho) _ _ (nonneg _ scale) align).
  pose proof (Rmult_le_compat_l ((t / rho)^2) _ _ ltac:(nra) cost).
  assert (cancel : (t^2 / rho) * S =
      2 * (t / rho) * (t * S) - (t / rho)^2 * (rho * S)).
  { field. lra. }
  nra.
Qed.

(* At an orbit maximum the forward value y cannot exceed x. *)
Theorem maximum_contrast (p x y z : R)
    (hp : 0 < p) (hx : 0 < x) (peak : y <= x) (hz : 0 < z)
    (bend : x^2 <= p * y * z) : x^2 <= p^2 * z^2.
Proof.
  pose proof (Rmult_le_compat_l (p * z) _ _ ltac:(nra) peak).
  assert (one : x <= p * z).
  { apply (Rmult_le_reg_l x _ _ hx). nra. }
  pose proof (Rmult_le_compat_l (p * z + x) _ _ ltac:(nra) one).
  nra.
Qed.

Theorem shifted_cost (e rho w z : R)
    (he : 0 <= e) (hr : 1 <= rho) (hw : 0 <= w)
    (shift : z <= rho * w) : w + e * z <= (1 + e) * rho * w.
Proof.
  pose proof (Rmult_le_compat_l e _ _ he shift).
  pose proof (Rmult_le_compat_r w _ _ hw hr).
  nra.
Qed.

Theorem cancellation (rho S D E J t : R)
    (rp : 0 < rho) (ep : 0 < E) (le : E <= S)
    (bound : (D-S)^2 <= rho*S*J) (low : J < t^2/rho*E) (ht : 0 <= t) :
    Rabs (D/S-1) < t.
Proof.
  assert (sp : 0 < S) by lra.
  assert (nn : 0 <= t^2/rho).
  { unfold Rdiv. apply Rmult_le_pos. nra. left. now apply Rinv_0_lt_compat. }
  pose proof (Rmult_le_compat_l (t^2/rho) _ _ nn le).
  assert (m : J < t^2/rho*S) by lra.
  apply (Rmult_lt_compat_r rho _ _ rp) in m.
  replace (t^2/rho*S*rho) with (t^2*S) in m by (field; lra).
  apply (Rmult_lt_compat_r S _ _ sp) in m.
  assert (h : (D-S)^2 < (t*S)^2) by nra.
  assert (k : 0 <= t*S) by nra.
  unfold Rabs. destruct (Rcase_abs (D/S-1)).
  - apply (Rmult_lt_reg_r S _ _ sp).
    replace ((-(D/S-1))*S) with (S-D) by (field; lra). nra.
  - apply (Rmult_lt_reg_r S _ _ sp).
    replace ((D/S-1)*S) with (D-S) by (field; lra). nra.
Qed.

Print Assumptions cancellation.
Print Assumptions volume_comparison.
Print Assumptions maximum_contrast.
Print Assumptions shifted_cost.
