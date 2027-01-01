import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace Perimeter

theorem variance (z u v : ℝ) (small : 10*z ≤ 1) (diag : (1-z)/4 ≤ u)
    (mean : v^2 ≤ z) : 1/8 ≤ u-v^2 := by linarith

theorem marked (k l β : ℝ) (p : 1 ≤ β) (h : 0 ≤ l) (many : l ≤ 7*k) :
    l/(35*β) ≤ k/(1+4*β) := by
  apply (div_le_div_iff₀ (by linarith) (by linarith)).mpr
  nlinarith

theorem lift (v m j r : ℝ) (p : 1/8 ≤ v) (h : j ≤ v) (g : 1 ≤ r)
    (cap : m ≤ j+(r-1)/4) : m ≤ 2*r*v := by nlinarith

theorem costs (x y m : ℝ) (hm : 0 ≤ m)
    (cs : x^2 ≤ m*y) (low : y ≤ x) : x ≤ m := by
  by_contra! bad
  nlinarith

theorem mass (v k z r : ℝ) (hp : 1/8 ≤ v) (p : 0 ≤ z)
    (small : k ≤ z) (big : r*v ≤ k) : r ≤ 8*z := by
  nlinarith [mul_le_mul_of_nonneg_left hp p]

theorem leak (a b c d : ℝ) (p : 0 ≤ c) (h : 0 ≤ d)
    (start : a^2 ≤ b*d) (bound : b ≤ c^2*d) : |a| ≤ c*d := by
  apply (sq_le_sq₀ (abs_nonneg a) (mul_nonneg p h)).mp
  rw [sq_abs]
  nlinarith [mul_le_mul_of_nonneg_right bound h]

open Real
theorem tangent (x t : ℝ) : exp t * (1+x-t) ≤ exp x := by
  have e := mul_le_mul_of_nonneg_left (add_one_le_exp (x-t)) (exp_pos t).le
  rw [← exp_add,show t+(x-t)=x by ring] at e
  linarith

theorem concave (x t p : ℝ) (hp : 0 ≤ p) (pu : p ≤ 1) :
    exp (p*x) ≤ (1-p)*exp (p*t) + p*exp ((p-1)*t)*exp x := by
  have a := mul_le_mul_of_nonneg_left (add_one_le_exp (p*(t-x))) (show 0 ≤ 1-p by linarith)
  have b := mul_le_mul_of_nonneg_left (add_one_le_exp ((p-1)*(t-x))) hp
  have c : 1 ≤ (1-p)*exp (p*(t-x)) + p*exp ((p-1)*(t-x)) := by linarith
  have h := mul_le_mul_of_nonneg_right c (exp_pos (p*x)).le
  rw [one_mul,add_mul,mul_assoc,mul_assoc p,← exp_add,← exp_add,
    show p*(t-x)+p*x=p*t by ring,
    show (p-1)*(t-x)+p*x=(p-1)*t+x by ring,exp_add ((p-1)*t),← mul_assoc p] at h
  exact h

#print axioms variance
#print axioms marked
#print axioms lift
#print axioms costs
#print axioms mass
#print axioms leak
#print axioms tangent
#print axioms concave
end Perimeter
