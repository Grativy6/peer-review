import SharpPrice
/-! Decide mobility in a complex two-vector span without division.
The pivot is formed with respect to the target, not the norm. -/
open scoped InnerProductSpace
noncomputable section
namespace SecondVoice
variable {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    (A : V →ₗ[ℂ] W) (t : ℝ)

def deficit (x : V) := t*‖x‖^2 - ‖A x‖^2
def cross (x y : V) := (t:ℂ)*inner ℂ x y - inner ℂ (A x) (A y)
def pivot (x y : V) := (deficit A t x : ℂ) • y - cross A t x y • x
def disc (x y : V) := deficit A t x * deficit A t y - ‖cross A t x y‖^2
def wins (x : V) := x ≠ 0 ∧ deficit A t x ≤ 0
def mobile (x y : V) := ∃ v ∈ Submodule.span ℂ ({x,y} : Set V), wins A t v

theorem on_diag (x : V) : cross A t x x = (deficit A t x:ℂ) := by
  rw [cross,inner_self_eq_norm_sq_to_K,inner_self_eq_norm_sq_to_K,deficit,
    Complex.ofReal_sub,Complex.ofReal_mul,Complex.ofReal_pow,Complex.ofReal_pow]
  rfl

theorem cross_combine (x y z : V) (a b : ℂ) :
    cross A t x (a • y + b • z) = a*cross A t x y + b*cross A t x z := by
  simp only [cross,map_add,map_smul,inner_add_right,inner_smul_right]
  ring

theorem independent_cost (x y : V) (h : cross A t x y = 0) (a b : ℂ) :
    deficit A t (a • x+b • y) = ‖a‖^2 * deficit A t x + ‖b‖^2 * deficit A t y := by
  have e : (t:ℂ) * inner ℂ (a • x) (b • y) =
      inner ℂ (A (a • x)) (A (b • y)) := by
    rw [map_smul,map_smul,inner_smul_left,inner_smul_left,inner_smul_right,inner_smul_right,
      ← sub_eq_zero]
    unfold cross at h
    linear_combination (starRingEnd ℂ a * b)*h
  have u := congrArg Complex.re e
  rw [Complex.re_ofReal_mul] at u
  unfold deficit
  rw [map_add,norm_add_sq (𝕜:=ℂ),norm_add_sq (𝕜:=ℂ)]
  simp only [map_smul,norm_smul,mul_pow] at u ⊢
  change t*(‖a‖^2*‖x‖^2 + 2*(inner ℂ (a • x) (b • y)).re + ‖b‖^2*‖y‖^2) -
    (‖a‖^2*‖A x‖^2 + 2*(inner ℂ (a • A x) (b • A y)).re + ‖b‖^2*‖A y‖^2) = _
  linarith only [u]

theorem cancelled (x y : V) : cross A t x (pivot A t x y) = 0 := by
  rw [pivot,sub_eq_add_neg,← neg_smul,cross_combine,on_diag]
  ring

theorem scale_cost (a : ℂ) (x : V) :
    deficit A t (a • x) = ‖a‖^2 * deficit A t x := by
  rw [deficit,deficit,map_smul,norm_smul,norm_smul,mul_pow,mul_pow]
  ring

theorem pivot_value (x y : V) :
    deficit A t (pivot A t x y) = deficit A t x * disc A t x y := by
  have h := independent_cost A t x _ (cancelled A t x y) (cross A t x y) 1
  rw [one_smul,norm_one,one_pow,one_mul,pivot,add_sub_cancel,
    scale_cost,Complex.norm_real,Real.norm_eq_abs,sq_abs] at h
  unfold disc pivot
  linarith only [h]

#print axioms on_diag
#print axioms cross_combine
#print axioms independent_cost
#print axioms cancelled
#print axioms scale_cost
#print axioms pivot_value
end SecondVoice
