import ManyLinks
/-! The spatial statistic really reacts on a finite interacting slice.
Endpoint signals requiring cancellation need not have one sign. -/
open MeasureTheory BothTurns
open scoped ComplexOrder
noncomputable section
namespace AllAtOnce

variable {X : Type*} [Group X] [TopologicalSpace X] [IsTopologicalGroup X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] (ν : Measure X)
    [IsProbabilityMeasure ν] [ν.IsOpenPosMeasure] (Ω : C(X,ℂ)) (op : ∀ x, 0 < Ω x)

include op in
theorem responds {f : X → ℝ} (cf : Continuous f) {h : X} {x : X} (ne : f (h*x) ≠ f x) :
    ∃ φ : X → ℝ, Continuous φ ∧ (∀ x, |φ x| ≤ 1) ∧ 0 < swing ν Ω φ h f := by
  let g : C(X,ℝ) := ⟨fun y => f y - f (h*y),by fun_prop⟩
  let M := 1+‖g‖
  have m : 0 < M := add_pos_of_pos_of_nonneg zero_lt_one (norm_nonneg _)
  let φ := fun y => g y/M
  have c : Continuous φ := g.continuous.div_const _
  refine ⟨φ,c,?_,?_⟩
  · intro y
    unfold φ
    rw [abs_div,abs_of_pos m,div_le_one m,← Real.norm_eq_abs]
    exact (g.norm_coe_le_norm _).trans (le_add_of_nonneg_left zero_le_one)
  have cc : Continuous (fun y => weight Ω y * φ y * (f y - f (h*y))) := by
    have w := wc Ω
    fun_prop
  apply integral_pos_of_integrable_nonneg_ne_zero cc (int ν cc) _
    (x:=x)
  · change weight Ω x*(g x/M)*g x ≠ 0
    have z : g x ≠ 0 := sub_ne_zero.mpr ne.symm
    exact mul_ne_zero (mul_ne_zero (wpos Ω x (op x)).ne' (div_ne_zero z m.ne')) z
  · intro y
    change 0 ≤ weight Ω y*(g y/M)*g y
    rw [mul_assoc,div_mul_eq_mul_div,← sq]
    exact mul_nonneg (wpos Ω y (op y)).le (div_nonneg (sq_nonneg _) m.le)

include op in
theorem one_mask (F : C(X,ℂ)) (h : X) (ne : ∃ x, F (h*x) ≠ F x) :
    ∃ φ : X → ℝ, Continuous φ ∧ (∀ x, |φ x| ≤ 1) ∧ 0 < signal ν Ω φ h F := by
  obtain ⟨x,xh⟩ := ne
  by_cases z : (F (h*x)).re = (F x).re
  · have t : (F (h*x)).im ≠ (F x).im := fun e => xh (Complex.ext z e)
    obtain ⟨φ,c,b,k⟩ := responds ν Ω op (f:=fun y => (F y).im)
      (by fun_prop) (h:=h) (x:=x) t
    exact ⟨φ,c,b,add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos k)⟩
  obtain ⟨φ,c,b,k⟩ := responds ν Ω op (f:=fun y => (F y).re)
    (by fun_prop) (h:=h) (x:=x) z
  exact ⟨φ,c,b,add_pos_of_pos_of_nonneg (sq_pos_of_pos k) (sq_nonneg _)⟩

#print axioms responds
#print axioms one_mask
end AllAtOnce
