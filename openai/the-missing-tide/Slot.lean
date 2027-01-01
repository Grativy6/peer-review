import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Two real nodes 1 and 2. Unit weights, inverted heights 2t and -t.
  Exact coefficients and an abstract calibrated reader. No dynamics assumed. -/
noncomputable section
namespace Slot
def q (l d : ℝ) := (3*l^2-d)/2
def c (l d : ℝ) := (5*l^3-3*l*d)/2
def term (p : ℝ → ℝ → ℝ) (b h x y z : ℝ) :=
  p (b*x+h*z) ((b^2+h^2)*(x^2+y^2+z^2))
def contrast (p : ℝ → ℝ → ℝ) (t x y z : ℝ) :=
  term p 1 (2*t) x y z + term p 2 (-t) x y z -
  term p 1 0 x y z - term p 2 0 x y z

-- Square-law coefficient at degree three, unit weight.
theorem cubic_jet (l d k : ℝ) :
    2*k + 2*l*q l d - 2*l*(2*q l d + l^2) + d*2*l = 0 ↔ k = c l d := by
  unfold q c
  constructor <;> intro e <;> linarith

theorem quiet (t x y z : ℝ) :
    contrast q t x y z = 5/2*t^2*(2*z^2-(x^2+y^2)) := by
  unfold contrast term q
  ring

-- Terms in yaw order 1, 2, 0. In particular the nuisance term is real.
theorem leak (t x y z : ℝ) :
    contrast c t x y z =
    -9*t^2*x*(x^2+y^2-4*z^2) - 15/2*t*z*(x^2-y^2)
    + (3*t+7*t^3)/2*z*(2*z^2-3*(x^2+y^2)) := by
  unfold contrast term c
  ring

def mean (t : ℝ) := (3/4 - (1+(2*t)^2)/2) + (3*4/4 - (4+(-t)^2)/2)
def first (t : ℝ) := (1-4*(2*t)^2)+2*(4-4*(-t)^2)

theorem trade (t : ℝ) :
    mean t = (15+5*first t)/48 ∧ mean t = 5/4 - 5/2*t^2 := by
  unfold mean first
  constructor <;> ring

-- cos θ - cos(2θ)/4 has zero first and second derivatives at zero.
theorem short_blind (w : ℝ) :
    w*(0+2*0)=0 ∧ -w^2*(1+4*(-1/4))=0 := by
  constructor <;> ring

def pick (w y1 y3 : ℝ) := (y3+4*w^2*y1)/(3*w^2)
theorem remove_second (w a b s r : ℝ) (hw : w ≠ 0) :
    pick w (w*(b+2*r)) (-w^3*(b+8*r)) = w*b ∧
    pick w (-w^2*(a+4*s)) (w^4*(a+16*s)) = -w^2*a := by
  unfold pick
  constructor <;> field_simp <;> ring

def project (x y a b : ℝ) := (x*a+y*b)/(a^2+b^2)
theorem decode (t a b : ℝ) (h : 0 < a^2+b^2) :
    5/4 - 5/2*project (t^2*a) (t^2*b) a b = mean t := by
  rw [(trade t).2]
  unfold project
  rw [show t^2*a*a+t^2*b*b=t^2*(a^2+b^2) by ring, mul_div_cancel_right₀ _ h.ne']

-- Post-filter error at most e times the baseline separation in Euclidean norm.
theorem stability (a b x y u e : ℝ) (h : 0 < a^2+b^2)
    (he : (x-u*a)^2+(y-u*b)^2 ≤ e^2*(a^2+b^2)) :
    (project x y a b-u)^2 ≤ e^2 := by
  unfold project
  rw [div_sub' h.ne', div_pow, div_le_iff₀ (pow_pos h 2)]
  linarith only [mul_le_mul_of_nonneg_right he h.le, sq_nonneg (a*y-b*x)]

-- a is displacement in internal parameters, b is |t-s|, x and y are
-- the observed displacements. Each residual has Lipschitz cost ≤ 1/8.
theorem patch (a b t s x y : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (ht : 1/4 ≤ t) (hs : 1/4 ≤ s)
    (hi : a ≤ x + (a+b)/8) (ho : (t+s)*b ≤ y + (a+b)/8) :
    a + b ≤ 4*(x+y) := by
  linarith [mul_nonneg (sub_nonneg.mpr ht) hb, mul_nonneg (sub_nonneg.mpr hs) hb]

end Slot

#print axioms Slot.cubic_jet
#print axioms Slot.quiet
#print axioms Slot.leak
#print axioms Slot.trade
#print axioms Slot.short_blind
#print axioms Slot.remove_second
#print axioms Slot.decode
#print axioms Slot.stability
#print axioms Slot.patch
