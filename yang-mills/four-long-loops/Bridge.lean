import Warm
import Mathlib.Tactic.Group

noncomputable section
namespace Bridge
def combine (a b s : ℝ) := (a-b)/4 + b*s
def plain (z p : ℝ) := combine ((1+4*z)^4) 1 (p^2)
def lifted (z p : ℝ) :=
  let c := 1+4*z
  let e := 1+2*z
  let h := 1+8*z+20*z^2
  let l := z+4*z^2+12*z^3
  9*plain z p - 12*combine ((e+4*z)*c^3) e (p^2) +
    combine ((h+4*l)*c^3) h (p^2) + 3*combine ((e+4*z)^2*c^2) (e^2) (p^2)

theorem first (z p : ℝ) :
    plain z p = p^2+4*z+24*z^2+64*z^3+64*z^4 := by
  unfold plain combine
  ring

theorem second (z p : ℝ) :
    lifted z p = p^2+4*z*(1-p^2)+(16+32*p^2)*z^2+160*z^3+624*z^4+1152*z^5+768*z^6 := by
  unfold lifted plain combine
  ring

theorem alternate (z p : ℝ) (hz : 0 < z) (hi : z ≤ 1) (hp : p^2 ≤ 1) :
    (1/4 ≤ z ∧ plain z p - p^2 ≤ 156*z^2) ∨
    (z ≤ 1/4 ∧ lifted z p - p^2 ≤ 4*z*(1-p^2)+148*z^2) := by
  rcases le_total (1/4) z with h|h
  · left; exact ⟨h,by rw [first];linarith only [Warm.raw z h hi]⟩
  · right; exact ⟨h,by rw [second];linarith only [Warm.tangent z p hz.le h hp]⟩

theorem error (M v w b u : ℝ)
    (noise : v ≤ 4096/M) (bias : |b| ≤ 63*u^2) (split : w = v + b^2) :
    w ≤ 4096/M + 3969*u^4 := by
  have r := sq_le_sq' (abs_le.mp bias).1 (abs_le.mp bias).2
  nlinarith only [r,noise,split]

theorem window (s v w : ℝ) (j : v ≤ 7801*s)
    (cover : s ≤ v/15602 + (1-1/15602)*w) : v ≤ 15601*w := by
  linarith

section
variable {G : Type*} [Group G]
theorem routes (a b c d p u v : G) :
    let x := a*u*d
    let y := b*v*d
    let z := d⁻¹*u⁻¹*c
    let h := d⁻¹*v⁻¹*p*u*d
    x*z = a*c ∧ y*h*z = b*p*c ∧ y*x⁻¹*(x*z)*(y*h*z)⁻¹ = b*(v*u⁻¹*p⁻¹)*b⁻¹ := by
  dsimp only
  constructor
  · group
  constructor <;> group
end

#print axioms first
#print axioms second
#print axioms alternate
#print axioms error
#print axioms window
#print axioms routes
end Bridge
