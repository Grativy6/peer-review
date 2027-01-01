import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

namespace Compass
noncomputable section

-- Flip the sign of the vertical branch while keeping the instrument fixed.
theorem selector (s c d : ℝ) : (-s)*c/d = -(s*c/d) := by ring

theorem feedback {A B C : Type*} (H : A → B) (Y : C → A) (ρ : B → B)
    (hr : Function.Involutive ρ) (y : A) (v : C) :
    ρ (H (Y v)) = ρ (H y) ↔ H (Y v) = H y :=
  hr.injective.eq_iff

-- At the changing site, both the horizontal component and squared norm
-- along the affine test path agree. The reader can be any function of these.
theorem quiet {A : Type*} (read : ℝ → ℝ → A) (L t : ℝ) :
    read (L+t) ((L+t)^2 + L^2) =
    read (L+t) ((L+t)^2 + (-L)^2) := by rw [neg_sq]

def outer (L s t : ℝ) := (L-3*t)^2 + L^2 + (s*L-t)^2
theorem outer_split (L t : ℝ) :
    outer L (-1) t - outer L 1 t = 4*L*t := by unfold outer; ring

-- Sum X cross T, subtract centroid cross total momentum.
theorem orbit_spin (L s : ℝ) :
    (L - L/5 = 4*L/5) ∧
    (s*L - (s*L/5*5-L/5) = L/5) ∧
    (-4*L - (-(L/5)*5) = -3*L) := by
  constructor
  · ring
  constructor <;> ring

theorem inner_spin (a u v : ℝ) :
    -a*v+a*v=0 ∧
    (a*(3*u)-a*u)+((-a)*(-3*u)-a*u)-(-2*a)*(-2*u)=0 ∧
    a*v+a*v+(-2*a)*(-2*v)=6*a*v := by
  constructor
  · ring
  constructor <;> ring

theorem arm_slope (a u : ℝ) :
    2*(3*a*(3*u)+a*(3*u)) - 2*(3*a*(-3*u)+(-a)*(3*u)) = 48*a*u := by ring

-- Contribution from the variable source only. kA,kB,kC are inverse cubes.
def bend (a L z kA kB kC : ℝ) :=
  2*((3*a*((L-a)*kA-(L+2*a)*kC) + a*((z-a)*kA-z*kC)) -
    (3*a*((L-a)*kB-(L+2*a)*kC) - a*((z+a)*kB-z*kC)))

theorem arm_bend (a L u v w : ℝ) :
    bend a L L u v w = 2*a*(4*(L-a)*u - (2*L-4*a)*v - 2*L*w) ∧
    bend a L (-L) v u w = -bend a L L u v w := by
  unfold bend
  constructor <;> ring

-- x=a/L in (0,1/2). p,q are the far and center distances
-- in units of sqrt(2)L. The near distance in those units is 1-x.
theorem clear (x p q : ℝ) (hx : 0 < x) (h : x < 1/2) (hp : 1 < p) (hq : 1 < q) :
    4*x < 4/(1-x)^2 - (2-4*x)/p^3 - 2/q^3 := by
  have ha : 0 < 1-x := by linarith
  have h₁ : 4 < 4/(1-x)^2 := by
    rw [lt_div_iff₀ (pow_pos ha 2)]
    nlinarith
  have h₂ : (2-4*x)/p^3 < 2-4*x := by
    have h3 : 1 < p^3 := one_lt_pow₀ hp (by decide)
    rw [div_lt_iff₀ (by linarith : 0 < p^3)]
    nlinarith
  have h₃ : 2/q^3 < 2 := by
    have h3 : 1 < q^3 := one_lt_pow₀ hq (by decide)
    rw [div_lt_iff₀ (by linarith : 0 < q^3)]
    linarith
  linarith

-- Two independent calibrated torque columns determine two signed components.
theorem two_axes (a b c d x y u v : ℝ) (hd : a*d-b*c ≠ 0)
    (h₁ : a*x+b*y=a*u+b*v) (h₂ : c*x+d*y=c*u+d*v) :
    x=u ∧ y=v := by
  constructor
  · apply mul_left_cancel₀ hd
    linarith only [congrArg (fun t => d*t) h₁, congrArg (fun t => b*t) h₂]
  · apply mul_left_cancel₀ hd
    linarith only [congrArg (fun t => c*t) h₁, congrArg (fun t => a*t) h₂]
end
end Compass
#print axioms Compass.selector
#print axioms Compass.feedback
#print axioms Compass.quiet
#print axioms Compass.outer_split
#print axioms Compass.orbit_spin
#print axioms Compass.inner_spin
#print axioms Compass.arm_slope
#print axioms Compass.arm_bend
#print axioms Compass.clear
#print axioms Compass.two_axes
