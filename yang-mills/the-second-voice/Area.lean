import FromReturns
/-! A strict positive area check is necessary when the two columns
might coincide. Collapse of the output area yields a concrete witness. -/
open scoped InnerProductSpace
noncomputable section
namespace SecondVoice
variable {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [NormedAddCommGroup W] [InnerProductSpace ℂ W]

def area2 (x y : V) := ‖x‖^2 * ‖y‖^2 - ‖inner ℂ x y‖^2

theorem shear (x y : V) (t : ℝ) (a : ℂ) :
    area2 x ((t:ℂ) • y - a • x) = t^2 * area2 x y := by
  have e : inner ℂ x x = ((‖x‖^2:ℝ):ℂ) := by
    rw [inner_self_eq_norm_sq_to_K,Complex.ofReal_pow];rfl
  unfold area2
  rw [norm_sub_sq (𝕜:=ℂ),inner_sub_right,inner_smul_right,inner_smul_right,inner_smul_right,e,
    inner_smul_left,Complex.conj_ofReal,← inner_conj_symm (𝕜:=ℂ) y x]
  simp only [norm_smul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs]
  simp only [RCLike.re_to_complex,← Complex.normSq_eq_norm_sq,Complex.normSq_apply,
    Complex.mul_re,Complex.mul_im,Complex.sub_re,Complex.sub_im,Complex.ofReal_re,
    Complex.ofReal_im,Complex.conj_re,Complex.conj_im]
  ring

theorem remainder (x y : V) :
    ‖((‖x‖^2:ℝ):ℂ) • y - inner ℂ x y • x‖^2 = ‖x‖^2*area2 x y := by
  have eq : inner ℂ x (((‖x‖^2:ℝ):ℂ) • y - inner ℂ x y • x) = 0 := by
    rw [inner_sub_right,inner_smul_right,inner_smul_right,inner_self_eq_norm_sq_to_K,
      Complex.ofReal_pow,mul_comm]; exact sub_self _
  by_cases hx : x = 0
  · simp [hx]
  have h := shear x y (‖x‖^2) (inner ℂ x y)
  rw [area2,eq,norm_zero,zero_pow (by decide : 2 ≠ 0),sub_zero] at h
  apply mul_left_cancel₀ (sq_pos_of_pos (norm_pos_iff.mpr hx)).ne'
  exact h.trans (by ring)

def cut (P : V →ₗ[ℂ] W) (x y : V) :=
  ((‖P x‖^2:ℝ):ℂ) • y - inner ℂ (P x) (P y) • x

theorem area_reply (P : V →ₗ[ℂ] W) (x y : V) {c : ℝ} (hc : 0 < c)
    (nonflat : 0 < area2 x y) (small : area2 (P x) (P y) ≤ c^2 * area2 x y)
    (loud : c*‖x‖^2 < ‖P x‖^2) :
    cut P x y ≠ 0 ∧ ‖P (cut P x y)‖^2 ≤ c*‖cut P x y‖^2 := by
  have pos := (mul_nonneg hc.le (sq_nonneg ‖x‖)).trans_lt loud
  have nx : x ≠ 0 := fun k => by simp [k,area2] at nonflat
  have gx := sq_pos_of_pos (norm_pos_iff.mpr nx)
  have mix : (‖P x‖^2)^2 * area2 x y ≤ ‖x‖^2 * ‖cut P x y‖^2 := by
    rw [← shear x y (‖P x‖^2) (inner ℂ (P x) (P y)),area2]
    exact sub_le_self _ (sq_nonneg _)
  have id : ‖P (cut P x y)‖^2 = ‖P x‖^2 * area2 (P x) (P y) := by
    rw [cut,map_sub,map_smul,map_smul,remainder]
  refine ⟨fun zero => ?_,?_⟩
  · rw [zero,norm_zero] at mix
    linarith only [mix,mul_pos (sq_pos_of_pos pos) nonflat]
  rw [id]
  apply le_of_mul_le_mul_left _ gx
  linarith only [mul_le_mul_of_nonneg_left small (mul_pos gx pos).le,
    mul_le_mul_of_nonneg_left mix hc.le,
    mul_le_mul_of_nonneg_right loud.le (mul_pos (mul_pos hc pos) nonflat).le]

#print axioms shear
#print axioms remainder
#print axioms area_reply
end SecondVoice
