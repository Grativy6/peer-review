import AreaLaw
/-! Recover the area using only squared norms, including both quadratures. -/
open scoped InnerProductSpace
noncomputable section
namespace SecondVoice
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

def meter (x y plus quarter : ℝ) := 4*x*y-(plus-x-y)^2-(quarter-x-y)^2

theorem read_area (x y : V) :
    meter (‖x‖^2) (‖y‖^2) (‖x+y‖^2) (‖x+Complex.I • y‖^2) = 4*area2 x y := by
  rw [meter,norm_add_sq (𝕜:=ℂ),norm_add_sq (𝕜:=ℂ),inner_smul_right,
    norm_smul,Complex.norm_I,one_mul,area2,RCLike.re_to_complex,RCLike.re_to_complex,
    Complex.mul_re,Complex.I_re,Complex.I_im,← Complex.normSq_eq_norm_sq,
    Complex.normSq_apply]
  ring

def gauge (x y : V) :=
  meter (‖x‖^2) (‖y‖^2) (‖x+y‖^2) (‖x+Complex.I • y‖^2)

theorem read_test {x y : V} (P : V →L[ℂ] V) (c : ℝ) :
    (0 < gauge x y ∧ gauge (P x) (P y) ≤ c^2*gauge x y) ↔
      (0 < area2 x y ∧ area2 (P x) (P y) ≤ c^2*area2 x y) := by
  simp only [gauge,read_area]
  constructor <;> rintro ⟨p,h⟩ <;> constructor <;> linarith only [p,h]

#print axioms read_area
#print axioms read_test
end SecondVoice
