import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Coordinate calculations on unit quaternions. The rule of four evaluates
quadratics with second moment I/4. No Haar or lattice measure is assumed. -/
noncomputable section
namespace Corner

structure Q where
  r : ℝ
  i : ℝ
  j : ℝ
  k : ℝ

def mul (x y : Q) : Q :=
  ⟨x.r*y.r - x.i*y.i - x.j*y.j - x.k*y.k,
   x.r*y.i + x.i*y.r + x.j*y.k - x.k*y.j,
   x.r*y.j - x.i*y.k + x.j*y.r + x.k*y.i,
   x.r*y.k + x.i*y.j - x.j*y.i + x.k*y.r⟩

def dot (x y : Q) := x.r*y.r + x.i*y.i + x.j*y.j + x.k*y.k
def unit (x : Q) := dot x x = 1
def e : Q := ⟨1,0,0,0⟩
def I : Q := ⟨0,1,0,0⟩
def J : Q := ⟨0,0,1,0⟩
def K : Q := ⟨0,0,0,1⟩
def minus : Q := ⟨-1,0,0,0⟩
def four (f : Q → ℝ) := f e + f I + f J + f K

def readings (x y z h : Q) :=
  (x.r, y.r, (mul x z).r, (mul (mul y h) z).r)

def w (x y z h : Q) := x.r * y.r * (mul x z).r * (mul (mul y h) z).r

theorem quadratic (a b : Q) :
    four (fun x => (mul x a).r * (mul x b).r) / 4 = dot a b / 4 := by
  simp only [four, e, I, J, K, mul, dot]
  ring

private theorem select_real (f : Q → ℝ) :
    four (fun x => x.r * f x) = f e := by
  simp [four, e, I, J, K]

theorem cubature (h : Q) :
    four (fun z => four (fun y => four (fun x => w x y z h))) / 64 = h.r / 64 := by
  have step (y z : Q) :
      four (fun x => w x y z h) = y.r * (z.r * (mul (mul y h) z).r) := by
    simp only [w, mul_assoc, select_real]
    simp [e, mul]
  simp only [step, select_real]
  simp [mul, e]

theorem collision :
    unit I ∧ unit e ∧ unit minus ∧
    readings I I e e = readings I I e minus ∧ e.r ≠ minus.r := by
  norm_num [unit, dot, readings, I, e, minus, mul]

private theorem real_bound {x : Q} (hx : unit x) : |x.r| ≤ 1 := by
  unfold unit dot at hx
  apply abs_le.mpr
  constructor <;> nlinarith [sq_nonneg x.i, sq_nonneg x.j, sq_nonneg x.k]

private theorem translate (x a b : Q) :
    dot (mul x a) (mul x b) = dot x x * dot a b := by
  simp only [dot, mul]
  ring

private theorem product {x y : Q} (hx : unit x) (hy : unit y) : unit (mul x y) := by
  unfold unit at *
  rw [translate, hx, hy, one_mul]

theorem replacement (x a b : Q) (hx : unit x) (ha : unit a) (hb : unit b) :
    |(mul x a).r * (mul x b).r - dot a b / 4| ≤ 3/4 := by
  have basic (u v : Q) : 2*u.r*v.r = (mul u v).r + dot u v := by
    simp only [dot, mul]
    ring
  have id := basic (mul x a) (mul x b)
  rw [translate, show dot x x = 1 from hx, one_mul] at id
  have p := abs_le.mp (real_bound (product (product hx ha) (product hx hb)))
  let c : Q := ⟨b.r,-b.i,-b.j,-b.k⟩
  have hc : unit c := by simpa [c, unit, dot] using hb
  have eq : dot a b = (mul a c).r := by simp [c, dot, mul]
  have d : -1 ≤ dot a b ∧ dot a b ≤ 1 := by
    rw [eq]
    exact abs_le.mp (real_bound (product ha hc))
  exact abs_le.mpr (by constructor <;> linarith)

theorem one_leg (x z : Q) (hx : unit x) (hz : unit z) :
    |x.r * (mul x z).r - z.r/4| ≤ 3/4 := by
  have he : unit e := by norm_num [unit, dot, e]
  simpa [e, mul, dot] using replacement x e z hx he hz

#print axioms quadratic
#print axioms cubature
#print axioms collision
#print axioms replacement
#print axioms one_leg
end Corner
