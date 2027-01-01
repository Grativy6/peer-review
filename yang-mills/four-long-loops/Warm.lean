import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

noncomputable section
namespace Warm

/-- B is the mean of 1-t² and v is the axial variance. -/
theorem axial (β κ B v : ℝ) (beta : 1 ≤ β) (small : κ ≤ 6*β)
    (positive : 0 ≤ κ) (nonneg : 0 ≤ v)
    (ibp : 3 ≤ (4+κ)*B) (stein : B ≤ (3+2*κ)*v) :
    1 ≤ 50*β^2*v := by
  have h : B ≤ 15*β*v := by nlinarith
  have g : 0 ≤ B := by by_contra! bad; nlinarith
  have a : 3 ≤ 10*β*B := by nlinarith
  linarith only [a,mul_le_mul_of_nonneg_left h (by linarith : 0 ≤ β)]

theorem transverse (κ B : ℝ) (positive : 0 ≤ κ) (nonneg : 0 ≤ B)
    (ibp : 3 ≤ (4+κ)*B) : 1-B/3 ≤ (3+2*κ)*(B/3) := by nlinarith

theorem shrink (β κ m B : ℝ) (hb : 0 < β) (hk : κ ≤ 6*β)
    (p : 0 ≤ B) (mom : 3*m ≤ κ*B) (v : B ≤ 1-m^2) :
    m ≤ 4*β/(1+4*β) := by
  rw [le_div_iff₀ (by positivity)]
  have h : B ≤ 2*(1-m) := by nlinarith [sq_nonneg (1-m)]
  linarith only [mom,mul_le_mul_of_nonneg_right hk p,mul_le_mul_of_nonneg_left h hb.le]

/-- Three replacements, each charged in the units left by the last. -/
theorem sixty_three (a b c d z : ℝ)
    (s : |a-b/4| ≤ 3*z/4) (t : |b-c/4| ≤ 3*z/4)
    (u : |c-d/4| ≤ 3*z/4) : |64*a-d| ≤ 63*z := by
  rcases abs_le.mp s with ⟨s₁,s₂⟩
  rcases abs_le.mp t with ⟨t₁,t₂⟩
  rcases abs_le.mp u with ⟨u₁,u₂⟩
  rw [abs_le]
  constructor <;> linarith

theorem raw (z : ℝ) (lo : 1/4 ≤ z) (hi : z ≤ 1) :
    4*z+24*z^2+64*z^3+64*z^4 ≤ 156*z^2 := by
  have p : 0 ≤ z := by linarith
  have a : 4*z ≤ 20*z^2-16*z^3 := by
    linarith only [mul_nonneg (mul_nonneg p (sub_nonneg.mpr lo)) (sub_nonneg.mpr hi)]
  have b : z^3 ≤ z^2 := by nlinarith [mul_le_mul_of_nonneg_left hi (sq_nonneg z)]
  have c : z^4 ≤ z^3 := by nlinarith [mul_le_mul_of_nonneg_left hi (pow_nonneg p 3)]
  linarith

theorem tangent (z p : ℝ) (lo : 0 ≤ z) (hi : z ≤ 1/4) (lim : p^2 ≤ 1) :
    (16+32*p^2)*z^2+160*z^3+624*z^4+1152*z^5+768*z^6 ≤ 148*z^2 := by
  have b (k : ℕ) : z^(k+1) ≤ z^k/4 := by
    rw [pow_succ]; linarith only [mul_le_mul_of_nonneg_left hi (pow_nonneg lo k)]
  linarith only [b 2,b 3,b 4,b 5,mul_le_mul_of_nonneg_right lim (sq_nonneg z)]

theorem transfer (V J M : ℝ) (hp : 0 < V) (hj : 0 ≤ J)
    (cs : V^2 ≤ J*M) (price : M ≤ 7801*V) : V ≤ 7801*J := by
  apply le_of_mul_le_mul_right _ hp
  linarith only [cs,mul_le_mul_of_nonneg_left price hj]

theorem warm_bound (z V J M : ℝ) (hp : 0 < V) (hj : 0 ≤ J)
    (upper : J ≤ V) (cs : V^2 ≤ J*M) (v : z^2 ≤ 50*V)
    (bound : M ≤ J + 156*z^2 ∨ M ≤ J + 60*V + 148*z^2) :
    V ≤ 7801*J := by
  apply transfer V J M hp hj cs
  rcases bound with h|h <;> linarith

#print axioms axial
#print axioms transverse
#print axioms shrink
#print axioms sixty_three
#print axioms raw
#print axioms tangent
#print axioms transfer
#print axioms warm_bound
end Warm
