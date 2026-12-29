import UnitaryCharacter
/-! Bound both orientations of a word without commuting any letters. -/
open Module YM.Wilson
open scoped InnerProductSpace
noncomputable section
namespace BothTurns
variable {G V : Type*} [Group G] [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (π : G →* (V ≃ₗᵢ[ℂ] V))

def Size (h : G) (b : ℝ) := ∀ z, ‖π h z - z‖ ≤ b*‖z‖

structure Bend (x p m : G) (b : ℝ) : Prop where
  pos : 0 ≤ b
  plus : ∀ z, ‖π p z - π x z‖ ≤ b*‖z‖
  minus : ∀ z, ‖π m z - π x z‖ ≤ b*‖z‖
  curve : ∀ z, ‖(π p z - π x z)+(π m z - π x z)‖ ≤ b^2*‖z‖

theorem inverse {h : G} {b : ℝ} (s : Size π h b) : Size π h⁻¹ b := by
  intro z
  have e := s (π h⁻¹ z)
  rw [show π h (π h⁻¹ z) = z by simp,
    (π h⁻¹).norm_map] at e
  exact (norm_sub_rev _ _).le.trans e

theorem turn {h : G} {b : ℝ} (hb : 0 ≤ b) (s : Size π h b) :
    Bend π 1 h h⁻¹ b := by
  refine ⟨hb,?_,?_,?_⟩
  · simpa [map_one] using (show ∀ z, ‖π h z-z‖ ≤ b*‖z‖ from s)
  · intro z;simpa using inverse π s z
  intro z
  have t := (s (z - π h⁻¹ z)).trans (mul_le_mul_of_nonneg_left
    ((norm_sub_rev _ _).le.trans (inverse π s z)) hb)
  rw [map_sub,show π h (π h⁻¹ z) = z by simp,
    ← mul_assoc,← sq] at t
  rw [map_one]
  apply le_trans _ t
  apply le_of_eq
  congr 1
  change π h z - z + (π h⁻¹ z - z) = π h z - z - (z - π h⁻¹ z)
  abel

theorem still (g : G) : Bend π g g g 0 := by constructor <;> simp

variable {π} {x p m y r s : G} {b c : ℝ}
theorem Bend.join (l : Bend π x p m b) (u : Bend π y r s c) :
    Bend π (x*y) (p*r) (m*s) (b+c) := by
  have single {x' y' : G} (h : ∀ z, ‖π x' z-π x z‖ ≤ b*‖z‖)
      (g : ∀ z, ‖π y' z-π y z‖ ≤ c*‖z‖) (z : V) :
      ‖π (x'*y') z-π (x*y) z‖ ≤ (b+c)*‖z‖ := by
    simp only [map_mul,LinearIsometryEquiv.coe_mul,Function.comp_apply]
    rw [add_mul]
    rw [← sub_add_sub_cancel _ (π x (π y' z)) _]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · simpa only [(π y').norm_map] using h (π y' z)
    · rw [← map_sub,(π x).norm_map];exact g z
  refine ⟨add_nonneg l.pos u.pos,single l.plus u.plus,single l.minus u.minus,fun z => ?_⟩
  let d := fun (a : G) (w : V) => π a w-π x w
  have lp := l.curve (π y z)
  rw [(π y).norm_map] at lp
  have rp := l.plus (π r z-π y z) |>.trans (mul_le_mul_of_nonneg_left (u.plus z) l.pos)
  have rm := l.minus (π s z-π y z) |>.trans (mul_le_mul_of_nonneg_left (u.minus z) l.pos)
  have mid := u.curve z
  let w := (π r z-π y z)+(π s z-π y z)
  have ew : ‖π x w‖ ≤ c^2*‖z‖ := by rw [(π x).norm_map];exact mid
  have e : (π (p*r) z-π (x*y) z)+(π (m*s) z-π (x*y) z) =
      ((d p (π y z)+d m (π y z))+π x w) +
        (d p (π r z-π y z)+d m (π s z-π y z)) := by
    simp only [d,w,map_mul,LinearIsometryEquiv.coe_mul,Function.comp_apply,map_add,map_sub]
    abel
  rw [e]
  refine (norm_add_le _ _).trans ((add_le_add
    ((norm_add_le _ _).trans (add_le_add lp ew))
    ((norm_add_le _ _).trans (add_le_add rp rm))).trans_eq ?_)
  ring

theorem translated {h : G} (hb : 0 ≤ b) (u : Size π h b) (x : G) :
    Bend π x (h*x) (h⁻¹*x) b := by
  simpa using (turn π hb u).join (still π x)

theorem reversed {h : G} (hb : 0 ≤ b) (u : Size π h b) (x : G) :
    Bend π x⁻¹ (h*x)⁻¹ (h⁻¹*x)⁻¹ b := by
  simpa only [mul_inv_rev,inv_inv,mul_one,zero_add] using
    (still π x⁻¹).join (turn π hb (inverse π u))

#print axioms inverse
#print axioms turn
#print axioms still
#print axioms Bend.join
#print axioms translated
#print axioms reversed
end BothTurns
