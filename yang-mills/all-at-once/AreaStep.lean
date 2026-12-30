import Area
/-! A contracting operator loses at least as much squared area as
the squared norm fraction it loses on any chosen direction in the plane. -/
open SecondVoice
open scoped InnerProductSpace
noncomputable section
namespace AllAtOnce
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

theorem area_nn (x y : V) : 0 ≤ area2 x y := by
  have h := pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm (𝕜:=ℂ) x y) 2
  rw [mul_pow] at h
  exact sub_nonneg.mpr h

theorem flip (x y : V) : area2 x y = area2 y x := by
  rw [area2,area2,mul_comm,← inner_conj_symm (𝕜:=ℂ) x y,RCLike.norm_conj]

theorem scale_right (x y : V) (a : ℂ) : area2 x (a • y) = ‖a‖^2*area2 x y := by
  rw [area2,area2,norm_smul,inner_smul_right,norm_mul,mul_pow,mul_pow]
  ring

theorem change_base (x y : V) (a b : ℂ) :
    area2 (a • x + b • y) x = ‖b‖^2*area2 x y := by
  rw [flip]
  have h := shear x (b • y) 1 (-a)
  rw [Complex.ofReal_one,one_smul,neg_smul,sub_neg_eq_add,add_comm,one_pow,one_mul,
    scale_right] at h
  exact h

variable (T : V →L[ℂ] V) (con : ∀ w, ‖T w‖ ≤ ‖w‖)

include con
theorem first (x y : V) (nz : x ≠ 0) :
    ‖x‖^2*area2 (T x) (T y) ≤ ‖T x‖^2 * area2 x y := by
  let w := ((‖x‖^2:ℝ):ℂ) • y - inner ℂ x y • x
  have h := pow_le_pow_left₀ (norm_nonneg _) (con w) 2
  have u : area2 (T x) (T w) ≤ ‖T x‖^2 * ‖w‖^2 :=
    (sub_le_self _ (sq_nonneg _)).trans (mul_le_mul_of_nonneg_left h (sq_nonneg _))
  unfold w at u
  rw [map_sub,map_smul,map_smul,shear,remainder] at u
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos (norm_pos_iff.mpr nz))
  linarith only [u]

theorem slice (x y : V) (a b : ℂ) (nb : b ≠ 0) {d : ℝ}
    (live : a • x+b • y ≠ 0)
    (drop : ‖T (a • x+b • y)‖^2 ≤ d*‖a • x+b • y‖^2) :
    area2 (T x) (T y) ≤ d*area2 x y := by
  have u := (first T con _ x live).trans (mul_le_mul_of_nonneg_right drop (area_nn _ _))
  rw [map_add,map_smul,map_smul,change_base,change_base] at u
  apply le_of_mul_le_mul_left _ (mul_pos (sq_pos_of_pos (norm_pos_iff.mpr live))
    (sq_pos_of_pos (norm_pos_iff.mpr nb)))
  linarith only [u]

theorem plane (x y w : V) {d : ℝ}
    (mem : w ∈ Submodule.span ℂ ({x,y} : Set V)) (live : w ≠ 0)
    (drop : ‖T w‖^2 ≤ d*‖w‖^2) :
    area2 (T x) (T y) ≤ d*area2 x y := by
  obtain ⟨a,b,rfl⟩ := Submodule.mem_span_pair.mp mem
  by_cases nb : b ≠ 0
  · exact slice T con _ _ _ _ nb live drop
  have na : a ≠ 0 := by intro h; simp [h,not_ne_iff.mp nb] at live
  rw [add_comm] at live drop
  rw [flip (T x),flip x]
  exact slice T con _ _ _ _ na live drop

theorem monotone (x y : V) : area2 (T x) (T y) ≤ area2 x y := by
  by_cases nx : x = 0
  · simp [nx,area2]
  have u := first T con x y nx
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos (norm_pos_iff.mpr nx))
  exact u.trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (norm_nonneg _) (con x) 2) (area_nn _ _))

#print axioms area_nn
#print axioms flip
#print axioms scale_right
#print axioms change_base
#print axioms first
#print axioms slice
#print axioms plane
#print axioms monotone
end AllAtOnce
