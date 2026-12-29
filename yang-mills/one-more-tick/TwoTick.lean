import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Order
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.Tactic.Linarith

/-!
The hidden response allowed by a second reading. Let C be the map out
of the retained space. For the application A = ε²I - CC*. A bound on the
whole discarded column gives D² ≤ A. We work with quadratic forms.
-/
open ContinuousLinearMap
open scoped InnerProductSpace
noncomputable section
namespace TwoTick
variable {V H : Type*} [NormedAddCommGroup V]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem largest {A D : H →L[ℂ] H} (pd : 0 ≤ D) (ok : D^2 ≤ A) :
    D ≤ CFC.sqrt A := by
  have h := CFC.sqrt_le_sqrt _ _ ok
  rwa [CFC.sqrt_sq D pd] at h

theorem envelope (A : H →L[ℂ] H) (pa : 0 ≤ A) :
    0 ≤ CFC.sqrt A ∧ (CFC.sqrt A)^2 = A :=
  ⟨CFC.sqrt_nonneg _, CFC.sq_sqrt A pa⟩

omit [CompleteSpace H] in
theorem form_le {D R : H →L[ℂ] H} (ord : D ≤ R) (y : H) :
    (inner ℂ y (D y)).re ≤ (inner ℂ y (R y)).re := by
  have k := (le_def.mp ord).re_inner_nonneg_right y
  change 0 ≤ (inner ℂ y ((R-D) y)).re at k
  rw [sub_apply, inner_sub_right, Complex.sub_re] at k
  exact sub_nonneg.mp k

omit [CompleteSpace H] in
/-- Complete the square without assuming a diagonal basis. -/
theorem response (R : H →L[ℂ] H) (pr : 0 ≤ R) (τ : ℝ)
    (ceiling : ∀ y, (inner ℂ y (R y)).re ≤ τ*‖y‖^2)
    (c z : H) (solve : (τ:ℂ) • z - R z = c) (y : H) :
    2*(inner ℂ c y).re + (inner ℂ y (R y)).re - τ*‖y‖^2 ≤ (inner ℂ c z).re := by
  have k := ceiling (y-z)
  have sym := (nonneg_iff_isPositive.mp pr).inner_left_eq_inner_right z y
  have swap : (inner ℂ y (R z)).re = (inner ℂ z (R y)).re := by
    rw [← sym]
    exact inner_re_symm (𝕜 := ℂ) y (R z)
  have mix : (inner ℂ y z).re = (inner ℂ z y).re := inner_re_symm (𝕜 := ℂ) y z
  have norm : (inner ℂ z z).re = ‖z‖^2 := (norm_sq_eq_re_inner (𝕜 := ℂ) z).symm
  rw [map_sub,inner_sub_left,inner_sub_right,inner_sub_right,
    Complex.sub_re,Complex.sub_re,Complex.sub_re,swap,norm_sub_sq (𝕜:=ℂ)] at k
  rw [← solve, inner_sub_left,inner_sub_left,inner_smul_left,inner_smul_left,
      Complex.conj_ofReal,Complex.sub_re,Complex.sub_re,Complex.re_ofReal_mul,
      Complex.re_ofReal_mul,norm,sym]
  have sy := (nonneg_iff_isPositive.mp pr).inner_left_eq_inner_right z z
  rw [sy]
  change (inner ℂ y (R y)).re - (inner ℂ z (R y)).re -
    ((inner ℂ z (R y)).re - (inner ℂ z (R z)).re) ≤
    τ*(‖y‖^2-2*(inner ℂ y z).re+‖z‖^2) at k
  rw [mix] at k
  linarith only [k]

/-- Exact criterion over all positive hidden completions with this cap.
B is the measured retained quadratic form. The completion may be tested
before imposing any extra Wilson-specific structure. -/
theorem robust_iff (A : H →L[ℂ] H) (pa : 0 ≤ A) (τ : ℝ)
    (ceiling : ∀ y, (inner ℂ y (CFC.sqrt A y)).re ≤ τ*‖y‖^2)
    (B : V → ℝ) (C F : V → H)
    (solve : ∀ x, (τ:ℂ) • F x - CFC.sqrt A (F x) = C x) :
    (∀ D : H →L[ℂ] H, 0 ≤ D → D^2 ≤ A →
      ∀ x y, B x + 2*(inner ℂ (C x) y).re + (inner ℂ y (D y)).re ≤
        τ*(‖x‖^2+‖y‖^2)) ↔
    (∀ x, B x + (inner ℂ (C x) (F x)).re ≤ τ*‖x‖^2) := by
  obtain ⟨pos,eq⟩ := envelope A pa
  constructor
  · intro all x
    have k := all _ pos eq.le x (F x)
    have t := congrArg (fun z => (inner ℂ (F x) z).re) (solve x)
    rw [inner_sub_right,inner_smul_right,Complex.sub_re,Complex.re_ofReal_mul,
      show (inner ℂ (F x) (F x)).re = ‖F x‖^2 from (norm_sq_eq_re_inner (𝕜 := ℂ) _).symm,
      show (inner ℂ (F x) (C x)).re = (inner ℂ (C x) (F x)).re from
        inner_re_symm (𝕜 := ℂ) _ _] at t
    linarith only [t,k]
  · intro cert D pd ok x y
    linarith only [form_le (largest pd ok) y, cert x,
      response _ pos τ ceiling _ _ (solve x) y]

theorem column_iff (A D : H →L[ℂ] H) (hA : IsSelfAdjoint A) (p : 0 ≤ D)
    (ε : ℝ) (cost : H → ℝ)
    (budget : ∀ y, (inner ℂ (A y) y).re = ε^2*‖y‖^2 - cost y) :
    D^2 ≤ A ↔ ∀ y, cost y + ‖D y‖^2 ≤ ε^2 * ‖y‖^2 := by
  have pd := nonneg_iff_isPositive.mp p
  have sa : IsSelfAdjoint (A-D^2) := hA.sub (pd.isSelfAdjoint.pow 2)
  have id (y : H) : (inner ℂ ((A-D^2) y) y).re = ε^2*‖y‖^2 - cost y - ‖D y‖^2 := by
    rw [sub_apply,inner_sub_left,Complex.sub_re,budget,pow_two D,mul_apply_eq_comp,
      pd.inner_left_eq_inner_right]
    rw [show (inner ℂ (D y) (D y)).re = ‖D y‖^2 from (norm_sq_eq_re_inner (𝕜 := ℂ) _).symm]
  rw [ContinuousLinearMap.le_def,ContinuousLinearMap.isPositive_def',and_iff_right sa]
  change (∀ y, 0 ≤ (inner ℂ ((A-D^2) y) y).re) ↔ _
  constructor
  · intro h y
    have t := h y
    rw [id] at t
    linarith
  · intro h y
    rw [id]
    linarith only [h y]

#print axioms column_iff
#print axioms largest
#print axioms envelope
#print axioms form_le
#print axioms response
#print axioms robust_iff
end TwoTick

