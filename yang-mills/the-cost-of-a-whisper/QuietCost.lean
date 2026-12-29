import ResidualCriterion
import Price
/-!
A finite reading certificate, raw cost, and the full strength that
has to survive a shrinking step. The input estimate for a raw record
comes from the separate spacetime link argument.
-/
open Filter Real YM.PhysicalTime YM.Wilson YM.Blocking ShortTime
open scoped Topology InnerProductSpace
noncomputable section
namespace QuietCost
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

theorem finite {S : ℝ → H →L[ℂ] H} (law : Law S) (x : H)
    (n K : ℕ) (hk : 0 < K) {d : ℝ} (hd : 0 ≤ d) (budget : (K:ℝ)*d ≤ 1) :
    ‖x-S d x‖ ≤ √(filtered (S 1) x (n+n) 0) + (n:ℝ)*(‖x‖/√(K:ℝ)) := by
  rw [weight _ _ (law.sym _ zero_le_one),Real.sqrt_sq (norm_nonneg _)]
  apply (law.split x n hd).trans
  apply add_le_add_right
  apply mul_le_mul_of_nonneg_left _ (by positivity : 0 ≤ (n:ℝ))
  rw [le_div_iff₀ (by positivity : 0 < √(K:ℝ))]
  apply (sq_le_sq₀ (by positivity) (norm_nonneg x)).mp
  rw [mul_pow,Real.sq_sqrt (by positivity),mul_comm]
  exact law.lag x hd K budget

theorem sum {I : Type*} (s : Finset I) (T : H →L[ℂ] H) (v : I → H)
    (B : I → ℝ) (η : ℝ) (bound : ∀ i ∈ s, ‖T (v i)‖ ≤ η * B i) :
    ‖T (∑ i ∈ s, v i)‖ ≤ η * ∑ i ∈ s, B i := by
  rw [map_sum,Finset.mul_sum]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum bound)

theorem required {c β B : ℝ} {r n : ℕ} (paid : c ≤ Price.deviation β r n * B) :
    c * exp (((r:ℝ)-4)*OrbitMix.rate n - 6*β) ≤ B := by
  rw [← neg_sub,exp_neg,← div_eq_mul_inv,div_le_iff₀ (Real.exp_pos _),mul_comm B]
  exact paid

theorem length {c β B : ℝ} {r n : ℕ} (hc : 0 < c) (hn : 0 < n)
    (paid : c ≤ Price.deviation β r n * B) :
    (r:ℝ) ≤ 4 + 16*(n:ℝ)^2*(6*β+log (B/c)) := by
  have p := required paid
  rw [mul_comm,← le_div_iff₀ hc] at p
  have h := Real.log_le_log (exp_pos _) p
  rw [Real.log_exp,OrbitMix.rate,mul_one_div,sub_le_iff_le_add,
      div_le_iff₀ (by positivity : 0 < 16*(n:ℝ)^2)] at h
  linarith only [h]

theorem projected (T : H →L[ℂ] H) (sym : ∀ x y, inner ℂ (T x) y = inner ℂ x (T y))
    (C : Submodule ℂ H) [C.HasOrthogonalProjection] {d : ℝ}
    (hd : 0 ≤ d) (fast : ∀ x ∈ C, ‖T x‖ ≤ d * ‖x‖) (z : H) :
    ‖C.starProjection z‖ ≤ ‖z-T z‖ + d*‖z‖ := by
  let u := C.starProjection z
  have mem : u ∈ C := C.starProjection_apply_mem z
  have ort := Submodule.inner_right_of_mem_orthogonal mem
    (Submodule.sub_starProjection_mem_orthogonal (K:=C) z)
  rw [inner_sub_right,sub_eq_zero] at ort
  have e : (inner ℂ u (z-T z)).re + (inner ℂ (T u) z).re = ‖u‖^2 := by
    rw [sym,inner_sub_right,← Complex.add_re,sub_add_cancel,ort]
    exact (norm_sq_eq_re_inner (𝕜:=ℂ) u).symm
  change ‖u‖ ≤ _
  have a := (Complex.re_le_norm _).trans (norm_inner_le_norm (𝕜:=ℂ) u (z-T z))
  have b := (Complex.re_le_norm _).trans ((norm_inner_le_norm (𝕜:=ℂ) (T u) z).trans
    (mul_le_mul_of_nonneg_right (fast _ mem) (norm_nonneg z)))
  by_cases h : ‖u‖ = 0
  · rw [h]
    exact add_nonneg (norm_nonneg _) (mul_nonneg hd (norm_nonneg _))
  · apply le_of_mul_le_mul_left _ (lt_of_le_of_ne (norm_nonneg u) (Ne.symm h))
    linarith only [a,b,e]

variable {V : ℕ → Type*} [∀ i, NormedAddCommGroup (V i)] [∀ i, InnerProductSpace ℂ (V i)]
    (T : ∀ i, V i →L[ℂ] V i) (z : ∀ i, V i)
    {b : ℝ} (mass : Tendsto (fun i => ‖z i‖^2) atTop (𝓝 b))
    (close : Tendsto (fun i => ‖z i - T i (z i)‖) atTop (𝓝 0))

include mass close
theorem erased (sym : ∀ i x y, inner ℂ (T i x) y = inner ℂ x (T i y))
    (C : ∀ i, Submodule ℂ (V i)) [∀ i, (C i).HasOrthogonalProjection]
    (d : ℕ → ℝ) (hd : ∀ i, 0 ≤ d i) (dz : Tendsto d atTop (𝓝 0))
    (fast : ∀ᶠ i in atTop, ∀ x ∈ C i, ‖T i x‖ ≤ d i * ‖x‖) :
    Tendsto (fun i => ‖(C i).starProjection (z i)‖) atTop (𝓝 0) := by
  have nz : Tendsto (fun i => ‖z i‖) atTop (𝓝 √b) := by
    simpa only [Real.sqrt_sq (norm_nonneg _)] using mass.sqrt
  have lim := close.add (dz.mul nz)
  rw [zero_mul,add_zero] at lim
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds lim
    (Eventually.of_forall (fun _ => norm_nonneg _))
  filter_upwards [fast] with i h
  exact projected (T i) (sym i) (C i) (hd i) h _

theorem price (β B : ℕ → ℝ) (r n : ℕ → ℕ)
    (bound : ∀ᶠ i in atTop, ‖T i (z i)‖ ≤ Price.deviation (β i) (r i) (n i) * B i)
    {c : ℝ} (hc : c < √b) :
    ∀ᶠ i in atTop, c * exp (((r i:ℝ)-4)*OrbitMix.rate (n i) - 6*β i) ≤ B i := by
  have nz : Tendsto (fun i => ‖z i‖) atTop (𝓝 √b) := by
    simpa only [Real.sqrt_sq (norm_nonneg _)] using mass.sqrt
  have lim := nz.sub close
  rw [sub_zero] at lim
  filter_upwards [lim.eventually (lt_mem_nhds hc),bound] with i h bnd
  apply required
  have d := norm_sub_norm_le (z i) (T i (z i))
  exact (le_trans h.le (show ‖z i‖ - ‖z i - T i (z i)‖ ≤ ‖T i (z i)‖ by linarith)).trans bnd

#print axioms finite
#print axioms sum
#print axioms required
#print axioms length
#print axioms projected
#print axioms erased
#print axioms price
end QuietCost

