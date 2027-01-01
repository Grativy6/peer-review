import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Coefficient identities, with the positive potential convention of III §2.
    d is inverse squared distance. u,v,h are the inverted position. -/
noncomputable section
namespace Tidal

def quad (w l d : ℝ) := w * (3*l^2 - d) / 2
def avg (w u v d : ℝ) := w * (3*(u^2+v^2)/4 - d/2)
def recover (w u v a : ℝ) := 3*(u^2+v^2)/2 - 2*a/w

-- Degree two in (w + w*l*s + c*s²)² (1 - 2*l*s + d*s²) = w².
theorem jet (w l d c : ℝ) (hw : 0 < w) :
    2*w*c + (w*l)^2 - 4*l*w*(w*l) + d*w^2 = 0 ↔ c = quad w l d := by
  unfold quad
  constructor
  · intro he
    apply mul_left_cancel₀ hw.ne'
    linarith
  · rintro rfl
    ring

theorem mean_axes (w u v d : ℝ) :
    (quad w u d + quad w v d)/2 = avg w u v d := by
  unfold quad avg
  ring

theorem repair (w u v d : ℝ) (hw : 0 < w) :
    recover w u v (avg w u v d) = d := by
  unfold recover avg
  field_simp
  ring

-- Inversion X = (u,v,h)/d. With mass β and distance R, β=w*R.
theorem geometry (u v h d : ℝ) (hd : u^2+v^2+h^2 = d) (hp : 0 < d) :
    (u/d)^2+(v/d)^2+(h/d)^2 = 1/d := by
  field_simp
  linarith

-- Horizontal position (x,0), mass B, distance R, velocity X.
def top (B x R t : ℝ) (m : ℕ) :=
  B / ((1+t)*R) * ((1+t)*x / ((1+t)*R)^2)^m

-- Choose x=R² and height ±√(R²-R⁴) for any 0<R≤1.
theorem collision (t : ℝ) (ht : -1 < t) (m : ℕ) (R : ℝ) (hr : 0 < R) :
    top R (R^2) R t m = top 1 1 1 t m := by
  have h : 0 < 1+t := by linarith
  unfold top
  congr 1
  · field_simp
  · congr 1
    field_simp

theorem split :
    avg 1 1 0 (1^2+0^2+0^2) = 1/4 ∧ avg 1 1 0 (1^2+0^2+1^2) = -1/4 := by
  unfold avg
  constructor <;> ring

def view (w u v h x y z : ℝ) :=
  quad w (u*x+v*y+h*z) ((u^2+v^2+h^2)*(x^2+y^2+z^2))

theorem yaw (w u v h x y z : ℝ) :
    (view w u v h x y z + view w u v h (-y) x z +
     view w u v h (-x) (-y) z + view w u v h y (-x) z)/4 =
    avg w u v (u^2+v^2+h^2) * (x^2+y^2-2*z^2) := by
  unfold view quad avg
  ring

-- A calibrated signed slot reading has the negative-potential convention.
theorem response (w u v d s : ℝ) (hw : 0 < w) (hs : s ≠ 0) :
    recover w u v (-(-avg w u v d * s) / s) = d := by
  rw [show -(-avg w u v d * s) / s = avg w u v d by field_simp]
  exact repair w u v d hw

theorem critical (a b x y z : ℝ) (hn : x^2+y^2+z^2 = 1) (hz : 3*z^2 = 1) :
    a * (x^2+y^2-2*z^2) = b * (x^2+y^2-2*z^2) := by
  rw [show x^2+y^2-2*z^2 = 0 by linarith, mul_zero, mul_zero]

-- A single coefficient of the second band, after the two positive
-- binomial constants and other high-mode data have been supplied.
theorem strip (k a b d : ℝ) (hb : b ≠ 0) :
    (k*a - k*(a-b*d))/b = k*d := by
  field_simp
  ring

end Tidal

#print axioms Tidal.jet
#print axioms Tidal.mean_axes
#print axioms Tidal.repair
#print axioms Tidal.geometry
#print axioms Tidal.collision
#print axioms Tidal.split
#print axioms Tidal.yaw
#print axioms Tidal.response
#print axioms Tidal.critical
#print axioms Tidal.strip
