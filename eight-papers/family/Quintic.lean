import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Paper 8. Scalar checks on the order split and the cyclotomic
calibration. Hypotheses on the L-functions stay external. -/
namespace Quintic

theorem possibilities (a b c d : ℕ)
    (conj1 : a = d) (conj2 : b = c) (all : a+b+c+d = 4) :
    (a,b,c,d) = (0,2,2,0) ∨ (a,b,c,d) = (1,1,1,1) ∨ (a,b,c,d) = (2,0,0,2) := by
  simp only [Prod.mk.injEq]
  omega

theorem ambiguous :
    ∃ f g : Fin 4 → ℕ, f ≠ g ∧
    (∀ v ∈ [f,g], v 0 = v 3 ∧ v 1 = v 2 ∧ v 0 + v 1 + v 2 + v 3 = 4) := by
  let f : Fin 4 → ℕ := fun _ => 1
  let g : Fin 4 → ℕ := fun i => if i = 0 ∨ i = 3 then 0 else 2
  refine ⟨f,g,fun e => ?_,?_⟩
  · have := congrFun e 0
    simp [f,g] at this
  · simp [f,g]

theorem inverse_factor {R : Type*} [CommRing R] (u : R)
    (h : 1+u+u^2+u^3+u^4=0) :
    u^2*(-1+u^2-2*u^3+2*u^4)*(3+4*u-4*u^3-3*u^4) = -5 := by
  linear_combination (5-5*u-3*u^2-u^3+7*u^4+4*u^5-6*u^6)*h

theorem ratio (a b : ℝ) (ha : 0 < a) (hb : 0 < b)
    (u : a^2=25/11-Real.sqrt 5) (v : b^2=25/11+Real.sqrt 5) :
    b/a=(11+5*Real.sqrt 5)/2 := by
  let t := Real.sqrt 5
  have h : t^2 = 5 := Real.sq_sqrt (by norm_num)
  have pos : 0 ≤ t := Real.sqrt_nonneg _
  have g : ((11+5*t)/2*a)^2 = b^2 := by
    rw [mul_pow,u,v]
    change ((11+5*t)/2)^2*(25/11-t) = 25/11+t
    linear_combination (-25*t/4-585/44)*h
  rw [div_eq_iff ha.ne']
  have nz : 0 < (11+5*t)/2*a+b := by positivity
  have f : ((11+5*t)/2*a-b)*((11+5*t)/2*a+b)=0 := by linarith
  exact (sub_eq_zero.mp ((mul_eq_zero.mp f).resolve_right nz.ne')).symm

theorem valuations (x y : ℤ) (v : 6*x+2*y=0) (w : -2*x+6*y=0) :
    x=0 ∧ y=0 := by omega

#print axioms possibilities
#print axioms ambiguous
#print axioms inverse_factor
#print axioms ratio
#print axioms valuations
end Quintic
