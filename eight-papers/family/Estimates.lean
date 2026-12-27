import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Local estimates, not formalizations of their upstream hypotheses.
The labels below refer to the December 25 reading order. -/
noncomputable section
open Filter Topology Finset
namespace Estimates

/-- Paper 1, Proposition 5.2. Uniform linear cost over the whole list. -/
theorem linear_cost (s : Finset ℕ) (b W : ℕ → ℝ)
    (lo : ∀ i ∈ s, 0 ≤ b i) (hi : ∀ i ∈ s, W i * b i ≤ 2) :
    ∑ i ∈ s, W i * b i ^ 2 ≤ 2 * ∑ i ∈ s, b i := by
  rw [mul_sum]
  exact sum_le_sum fun i h => by linarith [mul_le_mul_of_nonneg_right (hi i h) (lo i h)]

/-- Paper 4, section 90. Along radii on which the difference and
the regular part both have finite limits, no log atom survives. -/
theorem no_log {r f g : ℕ → ℝ} {u v c : ℝ}
    (small : Tendsto r atTop (𝓝[>] 0)) (hf : Tendsto f atTop (𝓝 u))
    (hg : Tendsto g atTop (𝓝 v))
    (identity : ∀ n, f n = g n + c * Real.log (r n)) : c = 0 ∧ u = v := by
  have hc : c = 0 := by
    by_contra h
    have ht := (hf.sub hg).div_const c
    have hl : Tendsto (fun n => Real.log (r n)) atTop (𝓝 ((u-v)/c)) := by
      refine ht.congr (fun n => ?_)
      simp only [identity,add_sub_cancel_left]
      field_simp
    have both := (hl.eventually (lt_mem_nhds (show (u-v)/c-1 < (u-v)/c by linarith)))
    have low := (Real.tendsto_log_nhdsGT_zero.comp small).eventually
      (eventually_lt_atBot ((u-v)/c-1))
    obtain ⟨n,hn,hg'⟩ := (both.and low).exists
    exact (not_lt.mpr (le_of_lt hn)) hg'
  have eq : f = g := by funext i; simpa [hc] using identity i
  exact ⟨hc,tendsto_nhds_unique hf (eq.symm ▸ hg)⟩

/-- Review extension to paper 5. Once the disk zeros are known,
bound their finite product for the consecutive integer samples. -/
theorem finite_price (t : ℕ → ℝ) (a : ∀ i, 1 < t i)
    (b : ∀ i, t i ≤ (i:ℝ)+2) (N : ℕ) :
    (∏ i ∈ range N, (1-1/t i)) ≤ 1 / ((N:ℝ)+1) := by
  induction N with
  | zero => simp
  | succ n ih =>
    have h := a n
    have pos : 0 < t n := by linarith
    have left : 0 ≤ 1 - 1/t n := sub_nonneg.mpr ((div_le_iff₀ pos).mpr (by linarith))
    have right : 1-1/t n ≤ 1-1/((n:ℝ)+2) :=
      sub_le_sub_left (one_div_le_one_div_of_le pos (b n)) _
    rw [prod_range_succ,Nat.cast_succ]
    refine (mul_le_mul ih right left (by positivity)).trans ?_
    have hh : (n:ℝ)+1+1 = (n:ℝ)+2 := by ring
    rw [hh]
    apply le_of_eq
    field_simp
    ring

/-- Paper 6, Proposition 7.3. Disk inclusion factor with rho=eta/4. -/
theorem disk {η T : ℝ} (a : 0 < η) (b : η < 1) (c : 0 < T) :
    2*T*(η/4)/(1-η/4) < η*T := by
  rw [div_lt_iff₀ (by linarith : 0 < 1-η/4)]
  linarith [mul_pos (mul_pos a c) (show 0 < 2-η by linarith)]

/-- Paper 7. Summability of the shifted exponential majorant for
the prime windows, assuming an actual positive uniform margin. -/
theorem windows {σ ε C : ℝ} (gap : ε < σ-1) (pos : 0 ≤ C)
    (a : ℕ → ℝ) (h : ∀ n, |a n| ≤ C / ((n:ℝ)+1) * Real.exp (n*(1-σ+ε))) :
    Summable a := by
  have g := Real.summable_exp_nat_mul_iff.mpr (show 1-σ+ε < 0 by linarith)
  apply Summable.of_norm_bounded (g.mul_left C)
  intro n
  rw [Real.norm_eq_abs]
  exact (h n).trans (mul_le_mul_of_nonneg_right
    (div_le_self pos (by simp)) (Real.exp_pos _).le)

#print axioms linear_cost
#print axioms no_log
#print axioms finite_price
#print axioms disk
#print axioms windows
end Estimates
