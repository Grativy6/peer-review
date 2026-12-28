import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/- A separate classroom example. No set theory imports. -/
namespace SineFrame

theorem height (z : ℂ) :
    ‖Complex.sin z‖ ^ 2 = Real.sin z.re ^ 2 + Real.sinh z.im ^ 2 := by
  rw [Complex.sin_eq, ← Complex.ofReal_sin, ← Complex.ofReal_cosh,
    ← Complex.ofReal_cos, ← Complex.ofReal_sinh, ← Complex.ofReal_mul,
    ← Complex.ofReal_mul, Complex.sq_norm, Complex.normSq_apply]
  simp only [Complex.add_re, Complex.add_im, Complex.mul_I_re, Complex.mul_I_im,
    Complex.ofReal_re, Complex.ofReal_im, neg_zero, add_zero, zero_add]
  simp only [← sq, mul_pow, Real.cosh_sq, Real.cos_sq']
  ring

theorem lower (z : ℂ) : |z.im| ≤ ‖Complex.sin z‖ := by
  apply le_trans (b := |Real.sinh z.im|)
  · rw [Real.abs_sinh, Real.self_le_sinh_iff]
    exact abs_nonneg _
  · rw [← sq_le_sq₀ (abs_nonneg _) (norm_nonneg _), sq_abs, height]
    exact le_add_of_nonneg_left (sq_nonneg _)

theorem upper (z : ℂ) {h : ℝ} (hz : |z.im| ≤ h) : ‖Complex.sin z‖ ≤ Real.cosh h := by
  apply le_trans (b := Real.cosh z.im)
  · rw [← sq_le_sq₀ (norm_nonneg _) (Real.cosh_pos _).le, height, Real.cosh_sq, add_comm]
    exact add_le_add_right (Real.sin_sq_le_one _) _
  · exact Real.cosh_le_cosh.mpr (hz.trans (le_abs_self h))

theorem sharp {h : ℝ} (hh : 0 ≤ h) :
    ∃ z : ℂ, |z.im| ≤ h ∧ ‖Complex.sin z‖ = Real.cosh h := by
  let z : ℂ := ⟨Real.pi / 2,h⟩
  refine ⟨z,by change |h| ≤ h; rw [abs_of_nonneg hh],?_⟩
  have e := height z
  change ‖Complex.sin z‖ ^ 2 = Real.sin (Real.pi / 2) ^ 2 + Real.sinh h ^ 2 at e
  rw [Real.sin_pi_div_two, one_pow, ← Real.cosh_sq'] at e
  exact le_antisymm ((sq_le_sq₀ (norm_nonneg _) (Real.cosh_pos _).le).mp e.le)
    ((sq_le_sq₀ (Real.cosh_pos _).le (norm_nonneg _)).mp e.ge)

theorem bounded_iff (D : Set ℂ) :
    (∃ B : ℝ, ∀ z ∈ D, ‖Complex.sin z‖ ≤ B) ↔ (∃ h : ℝ, ∀ z ∈ D, |z.im| ≤ h) := by
  constructor
  · rintro ⟨B, hb⟩
    exact ⟨B,fun z hz => (lower z).trans (hb z hz)⟩
  · rintro ⟨h, hh⟩
    exact ⟨Real.cosh h, fun z hz => upper z (hh z hz)⟩

theorem unbounded : ¬∃ B : ℝ, ∀ z : ℂ, ‖Complex.sin z‖ ≤ B := by
  rintro ⟨B,h⟩
  let z : ℂ := ⟨0,B+1⟩
  have e : B+1 ≤ B := (le_abs_self z.im).trans ((lower z).trans (h z))
  linarith

end SineFrame

#print axioms SineFrame.height
#print axioms SineFrame.sharp
#print axioms SineFrame.bounded_iff
#print axioms SineFrame.unbounded
