import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

namespace Shape
-- F is the difference of squared lengths. z is a dimensionless shape.
theorem similarity (f z : ℝ) :
    4^2*f/8^2 = f/4 ∧ z/8^2 = z/64 := by constructor <;> ring

-- At F=0 and S'=0, the second derivative equation from F=S D.
theorem normalized (s d f : ℝ) (hs : 0 < s) (h : f=s*d) :
    (0 < d ↔ 0 < f) ∧ (d < 0 ↔ f < 0) := by
  rw [h]
  constructor
  · exact (mul_pos_iff_of_pos_left hs).symm
  · exact ⟨fun hd => mul_neg_of_pos_of_neg hs hd,
      fun e => lt_of_not_ge (fun h => (not_lt_of_ge (mul_nonneg hs.le h)) e)⟩

-- If r=s1/s2 and D=(r²-1)/(r²+1), then (1-D)r²=1+D.
-- Twice differentiated at r=1,D=0 with r'=D'=v.
theorem ratio (v r2 d2 : ℝ) (h : -d2 - 4*v^2 + 2*v^2 + 2*r2 = d2) :
    r2 = d2+v^2 := by linarith

-- Z'=0, D'=p>0. Z''=a p², Z'''=b p³+3 a p D''
-- where b is the third derivative with respect to D.
theorem clockless (p q a b : ℝ) :
    p*(b*p^3+3*a*p*q)-3*q*(a*p^2)=p^4*b := by ring

-- Sufficient margin on the oriented third derivative numerator.
theorem survives (p q r t : ℝ) (hq : 0 < q) (hr : r < 0)
    (ht : 3*q*r < p*t) : 0 < p*t-3*q*r ∧ 0 < -(3*q*r) := by
  exact ⟨sub_pos.mpr ht, neg_pos.mpr (mul_neg_of_pos_of_neg (by linarith) hr)⟩
end Shape
#print axioms Shape.similarity
#print axioms Shape.normalized
#print axioms Shape.ratio
#print axioms Shape.clockless
#print axioms Shape.survives
