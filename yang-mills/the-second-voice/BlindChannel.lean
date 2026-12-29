import FourReadings
/-! A four-mode centered sector. Both scenarios use the same
positive diagonal transfer. The three real readings agree forever. -/
open scoped InnerProductSpace
noncomputable section
namespace SecondVoice.Control
open Complex (I)
abbrev V := EuclideanSpace ℂ (Fin 4)

def speed : Fin 4 → ℝ := ![7/8,1/8,7/8,1/8]
def T : V →ₗ[ℂ] V where
  toFun v := WithLp.toLp 2 (fun j => (speed j : ℂ)*v j)
  map_add' u v := by ext i; simp [mul_add]
  map_smul' c v := by ext i; simp [mul_left_comm]

def x : V := WithLp.toLp 2 ![1,1,0,0]
def y : V := WithLp.toLp 2 ![I,-I,0,0]
def z : V := WithLp.toLp 2 ![0,0,1,1]

theorem interval (j : Fin 4) : 0 < speed j ∧ speed j < 1 := by
  fin_cases j <;> norm_num [speed]

theorem powers (u : V) (n : ℕ) (j : Fin 4) :
    ((T^n) u) j = ((speed j : ℂ)^n)*u j := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ']
    change (speed j : ℂ) * ((T^n) u) j = _
    rw [ih,pow_succ',mul_assoc]

def record (v : V) (n : ℕ) := (inner ℂ v ((T^n) v)).re
theorem moments (v : V) (n : ℕ) :
    record v n = ∑ j, speed j ^ n * ‖v j‖^2 := by
  rw [record,EuclideanSpace.inner_eq_star_dotProduct,dotProduct,Complex.re_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [powers,Pi.star_apply,Complex.star_def,mul_assoc,Complex.mul_conj,
    ← Complex.ofReal_pow,Complex.re_ofReal_mul,Complex.ofReal_re,Complex.normSq_eq_norm_sq]

theorem unchanged (a b : ℝ) (n : ℕ) :
    record ((a:ℂ) • x+(b:ℂ) • y) n = record ((a:ℂ) • x+(b:ℂ) • z) n := by
  rw [moments,moments,Fin.sum_univ_four,Fin.sum_univ_four]
  simp [PiLp.add_apply,PiLp.smul_apply,x,y,z,speed,← Complex.normSq_eq_norm_sq,
    Complex.normSq_apply]
  ring

theorem combined (a b : ℂ) (n : ℕ) :
    record (a • x + b • z) n =
      ((7/8:ℝ)^n+(1/8:ℝ)^n)*(‖a‖^2+‖b‖^2) := by
  rw [moments,Fin.sum_univ_four]
  simp [x,z,speed]
  ring

theorem zero (v : V) : record v 0 = ‖v‖^2 := by
  rw [record,pow_zero]
  exact (norm_sq_eq_re_inner (𝕜:=ℂ) v).symm

theorem cancel (n : ℕ) : record (x+I • y) n = 4*(1/8:ℝ)^n := by
  rw [moments,Fin.sum_univ_four]
  norm_num [speed,x,y,Complex.I_mul_I,← Complex.normSq_eq_norm_sq,Complex.normSq_apply]
  ring

theorem one_yes : 0 < ‖x+I • y‖^2 ∧ record (x+I • y) 2 ≤ (1/4)*‖x+I • y‖^2 := by
  rw [← zero,cancel,cancel]
  norm_num

theorem other_no {v : V} (mem : v ∈ Submodule.span ℂ ({x,z} : Set V)) (nz : v ≠ 0) :
    1/4*‖v‖^2 < record v 2 := by
  have pos := sq_pos_of_pos (norm_pos_iff.mpr nz)
  obtain ⟨a,b,rfl⟩ := Submodule.mem_span_pair.mp mem
  rw [← zero,combined] at pos
  rw [← zero,combined,combined]
  linarith only [pos]

#print axioms interval
#print axioms powers
#print axioms moments
#print axioms unchanged
#print axioms combined
#print axioms zero
#print axioms cancel
#print axioms one_yes
#print axioms other_no
end SecondVoice.Control
