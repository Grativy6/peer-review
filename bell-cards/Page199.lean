import Mathlib

/- §IV of Bell (1964). A and B values may already have been averaged
   independently at each site. The four products use the same probability measure. -/
open MeasureTheory
open scoped InnerProductSpace
namespace BellReview

theorem scalar (a b x y : ℝ) (ha : |a| ≤ 1) (hb : |b| ≤ 1)
    (hx : |x| ≤ 1) (hy : |y| ≤ 1) :
    |a*x - a*y| ≤ 2 + b*x + b*y := by
  rw [← mul_sub, abs_mul]
  refine (mul_le_of_le_one_left (abs_nonneg _) ha).trans ?_
  rw [abs_le] at hb hx hy ⊢
  constructor
  · nlinarith [mul_nonneg (sub_nonneg.mpr hb.2) (sub_nonneg.mpr hy.2),
       mul_nonneg (by linarith : 0 ≤ 1 + b) (by linarith : 0 ≤ 1 + x)]
  · nlinarith [mul_nonneg (sub_nonneg.mpr hb.2) (sub_nonneg.mpr hx.2),
       mul_nonneg (by linarith : 0 ≤ 1 + b) (by linarith : 0 ≤ 1 + y)]

theorem four {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (a b x y : Ω → ℝ) (ha : ∀ t, |a t| ≤ 1) (hb : ∀ t, |b t| ≤ 1)
    (hx : ∀ t, |x t| ≤ 1) (hy : ∀ t, |y t| ≤ 1)
    (hax : Integrable (fun t => a t*x t) μ) (hay : Integrable (fun t => a t*y t) μ)
    (hbx : Integrable (fun t => b t*x t) μ) (hby : Integrable (fun t => b t*y t) μ) :
    |(∫ t, a t*x t ∂μ) - (∫ t, a t*y t ∂μ)| ≤
      2 + (∫ t, b t*x t ∂μ) + (∫ t, b t*y t ∂μ) := by
  have hc : Integrable (fun _ : Ω => (2:ℝ)) μ := integrable_const _
  rw [← integral_sub hax hay, ← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ?_
  calc
    _ ≤ ∫ t, 2 + b t*x t + b t*y t ∂μ := by
      apply integral_mono (hax.sub hay).norm ((hc.add hbx).add hby)
      intro t
      simpa [Real.norm_eq_abs] using scalar _ _ _ _ (ha t) (hb t) (hx t) (hy t)
    _ = _ := by
      have hsum : Integrable (fun t => 2 + b t*x t) μ := hc.add hbx
      rw [integral_add hsum hby, integral_add hc hbx, integral_const]
      simp

/-- u,v,w are a·b, a·c, b·c. e may be Bell's ε+δ.
    p,q,r,s are P(a,b), P(a,c), P(b,b), P(b,c). -/
theorem eq22 (u v w p q r s e : ℝ) (locality : |p-q| ≤ 2+r+s)
    (hp : |p+u| ≤ e) (hq : |q+v| ≤ e) (hr : |r+1| ≤ e) (hs : |s+w| ≤ e) :
    |v-u| + w - 1 ≤ 4*e := by
  rw [abs_le] at locality hp hq hr hs
  have e1 : |v-u| ≤ 4*e - w + 1 := by rw [abs_le]; constructor <;> linarith
  linarith

/-- The geometric ceiling on the right of (22), for all real inner product spaces. -/
theorem ceiling {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (a b c : H) (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hc : ‖c‖ = 1) :
    |⟪a,c⟫_ℝ - ⟪a,b⟫_ℝ| + ⟪b,c⟫_ℝ - 1 ≤ 1/2 := by
  rw [abs_sub_comm, ← inner_sub_right]
  have cs := abs_real_inner_le_norm a (b - c)
  rw [ha, one_mul] at cs
  have e := norm_sub_sq_real b c
  rw [hb,hc] at e
  nlinarith [sq_nonneg (‖b-c‖ - 1)]

theorem at_sixty (p q r s e : ℝ) (locality : |p-q| ≤ 2+r+s)
    (hp : |p+1/2| ≤ e) (hq : |q-1/2| ≤ e) (hr : |r+1| ≤ e) (hs : |s+1/2| ≤ e) :
    1/8 ≤ e := by
  have h := eq22 (1/2) (-(1/2)) (1/2) p q r s e locality hp
    (by simpa [sub_eq_add_neg] using hq) hr hs
  norm_num at h
  linarith

/-- Four independent directions give a stronger obstruction for a model
    required to fit every direction. Do not promote the three-setting sharpness. -/
theorem four_angles (p q r s e : ℝ) (locality : |p-q| ≤ 2+r+s)
    (hp : |p+Real.sqrt 2/2| ≤ e) (hq : |q-Real.sqrt 2/2| ≤ e)
    (hr : |r+Real.sqrt 2/2| ≤ e) (hs : |s+Real.sqrt 2/2| ≤ e) :
    (Real.sqrt 2 - 1)/2 ≤ e := by
  rw [abs_le] at locality hp hq hr hs
  linarith

end BellReview
