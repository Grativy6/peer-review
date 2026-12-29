import PositiveTimes
/-!
An interpolation estimate for a positive Gaussian chord.
The actual transport identity and the Poincaré estimate are explicit
hypotheses. No differentiation under a configuration integral is implicit.
-/
open Real Set
noncomputable section
namespace Across

def cost (b t : ℝ) := t*(1-t) + b*((1-t)^2+t^2)
def speed (b : ℝ) := 6/(1+4*b)
def area (b t : ℝ) := b*t + (1-2*b)*(t^2/2-t^3/3)
def weight (b t : ℝ) := 2*speed b*t-(speed b)^2*area b t

theorem area_slope (b t : ℝ) : HasDerivAt (area b) (cost b t) t := by
  have i := hasDerivAt_id' t
  have h := (i.const_mul b).add ((((i.pow 2).div_const 2).sub
    ((i.pow 3).div_const 3)).const_mul (1-2*b))
  convert h using 1
  · ext x; simp [area]
  unfold cost
  norm_num
  ring

theorem slope (b t : ℝ) :
    HasDerivAt (weight b) (2*speed b-(speed b)^2*cost b t) t := by
  have h := ((hasDerivAt_id' t).const_mul (2*speed b)).sub
    ((area_slope b t).const_mul ((speed b)^2))
  convert h using 1
  · ext x; simp [weight]
  simp

theorem endpoint {b : ℝ} (hb : 0 ≤ b) : weight b 1 = speed b := by
  unfold weight speed area
  have h : 0 < 1+4*b := by positivity
  field_simp
  ring

theorem combine {β C t a e d p : ℝ} (hβ : 0 < β)
    (pieces : a = d+p) (gaussian : d ≤ t*(1-t)/β*e)
    (pair : p ≤ C*((1-t)^2+t^2)*e) :
    a ≤ cost (β*C) t * (e/β) := by
  rw [pieces]
  apply (add_le_add gaussian pair).trans
  right
  unfold cost
  field_simp

theorem tangent {b t x v : ℝ} (hx : 0 ≤ x) (ht : 0 < cost b t)
    (pay : x ≤ cost b t * (-v)) :
    v+(2*speed b-(speed b)^2*cost b t)*x ≤ 0 := by
  apply le_of_mul_le_mul_left _ ht
  linarith only [pay,mul_nonneg hx (sq_nonneg (1-speed b*cost b t))]

/-- A curve across one transfer step. It may have unequal endpoint limits. -/
structure Budget (b : ℝ) (A : ℝ → ℝ) : Prop where
  nn : 0 ≤ b
  cont : ContinuousOn A (Icc 0 1)
  smooth : ∀ t ∈ Ioo (0:ℝ) 1, DifferentiableAt ℝ A t
  pos : ∀ t ∈ Ioo (0:ℝ) 1, 0 ≤ A t
  spend : ∀ t ∈ Ioo (0:ℝ) 1, A t ≤ cost b t * (-deriv A t)

theorem decay {b : ℝ} {A : ℝ → ℝ} (p : Budget b A) :
    A 1 ≤ A 0 * exp (-speed b) := by
  let h := fun t => A t * exp (weight b t)
  have c : Continuous (weight b) := continuous_iff_continuousAt.mpr
    (fun t => (slope b t).continuousAt)
  have m : AntitoneOn h (Icc 0 1) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _) (p.cont.mul c.rexp.continuousOn)
    · intro t ht
      rw [interior_Icc] at ht
      exact ((p.smooth t ht).mul (slope b t).differentiableAt.exp).differentiableWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      have u := ((p.smooth t ht).hasDerivAt.mul (slope b t).exp).deriv
      have a : 0 < cost b t := by
        unfold cost
        have := p.nn
        have := ht.1
        have w := sub_pos.mpr ht.2
        positivity
      rw [u]
      linarith only [mul_nonpos_of_nonpos_of_nonneg (tangent (p.pos t ht) a (p.spend t ht))
        (exp_pos (weight b t)).le]
  have x := m (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one) zero_le_one
  change A 1 * exp (weight b 1) ≤ A 0 * exp (weight b 0) at x
  rw [endpoint p.nn, show weight b 0 = 0 by simp [weight,area],exp_zero,mul_one] at x
  rw [exp_neg,← div_eq_mul_inv,le_div_iff₀ (exp_pos _)]
  exact x

#print axioms area_slope
#print axioms slope
#print axioms endpoint
#print axioms combine
#print axioms tangent
#print axioms decay
end Across

