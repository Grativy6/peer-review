import ThreeClose
/-! A closed translation triangle with nonzero signed proper time.
Only one space axis is needed. -/
open Filter YM.PhysicalTime YM.OperatorForm YM.RealTime YM.Ordered YM.Reflection YM.Joint
open scoped InnerProductSpace Topology
noncomputable section
namespace SecondVoice
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

def axis : R4 := EuclideanSpace.single (1:Fin 4) 1
def vel (a : ℝ) := ((1-a^2)/(1+a^2)) • axis
def ray (a : ℝ) := (1+a^2) • timeVector 1 + (1-a^2) • axis

theorem boost_ray {a : ℝ} (ha : 0 < a) :
    vel a 0 = 0 ∧ ‖vel a‖ < 1 ∧ (2*a) • boosted (vel a) = ray a := by
  have sq : 0 < 1+a^2 := by positivity
  have e : ‖vel a‖ = |(1-a^2)/(1+a^2)| := by
    simp [vel,axis,norm_smul,Real.norm_eq_abs,abs_div]
  have l : ‖vel a‖ < 1 := by
    rw [e,abs_lt,lt_div_iff₀ sq,div_lt_iff₀ sq]
    constructor <;> linarith only [sq_pos_of_pos ha]
  have k : Real.sqrt (1-‖vel a‖^2) = 2*a/(1+a^2) := by
    rw [e,sq_abs]
    apply (Real.sqrt_eq_iff_mul_self_eq_of_pos (by positivity)).mpr
    field_simp
    ring
  refine ⟨by simp [vel,axis],l,?_⟩
  rw [boosted,k,smul_smul,show 2*a*(2*a/(1+a^2))⁻¹=1+a^2 by field_simp,
    smul_add,vel,smul_smul,mul_div_cancel₀ _ sq.ne']
  rfl

theorem triangle {a b c m : ℝ} (ab : a ≠ b) (bc : b ≠ c) (ca : c ≠ a) (hm : 0 < m) :
    ∃ r s t : ℝ, r • ray a + s • ray b + t • ray c = 0 ∧
      phase (r*(2*a)) m * phase (s*(2*b)) m * phase (t*(2*c)) m = -1 := by
  let d := 2*(a-b)*(b-c)*(c-a)*m
  have ne : d ≠ 0 := by
    unfold d
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num)
      (sub_ne_zero.mpr ab)) (sub_ne_zero.mpr bc)) (sub_ne_zero.mpr ca)) hm.ne'
  let k := Real.pi/d
  let r := k*(b^2-c^2)
  let s := k*(c^2-a^2)
  let t := k*(a^2-b^2)
  refine ⟨r,s,t,?_,?_⟩
  · unfold ray r s t
    module
  · have dt : (r*(2*a)+s*(2*b)+t*(2*c))*m = Real.pi := by
      calc
        _ = k*d := by unfold r s t d; ring
        _ = _ := div_mul_cancel₀ _ ne
    rw [← phase_add,← phase_add,phase,dt,mul_comm,Complex.exp_pi_mul_I]

#print axioms boost_ray
#print axioms triangle
end SecondVoice
