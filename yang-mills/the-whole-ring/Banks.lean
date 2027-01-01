import Mathlib.Tactic.Group
import Mathlib.Tactic.Ring
import Mathlib.Analysis.SpecificLimits.Normed

/-! A word starts at a prescribed vertex. Each pair gives the edge
transport and next vertex. Thus consecutive endpoints match by construction.
Products follow travel order. The two fixed banks are already invertible. -/
namespace Banks

section Travel
variable {G K V : Type*} [Group G] [Group K] (ρ : G →* K) (A B : K)

def record (x : G) := A * ρ x * B

/-- Take the ratio of two observed matrices with the same suffix. -/
def edge (p e q s : G) :=
  record ρ A B (p * e * s) * (record ρ A B (q * s))⁻¹

theorem decode (p e q s : G) :
    edge ρ A B p e q s = A * ρ (p * e * q⁻¹) * A⁻¹ := by
  simp only [edge, record, map_mul, map_inv]
  group

theorem reverse_edge (p e q s t : G) :
    edge ρ A B q e⁻¹ p t = (edge ρ A B p e q s)⁻¹ := by
  simp only [decode, map_mul, map_inv]
  group

theorem join (p e q f r s t u : G) :
    edge ρ A B p e q s * edge ρ A B q f r t =
      edge ρ A B p (e * f) r u := by
  simp only [decode, map_mul, map_inv]
  group

variable (P S : V → G)

def finish (x : V) : List (G × V) → V
  | [] => x
  | (_,y) :: rest => finish y rest

def actual : List (G × V) → G
  | [] => 1
  | (e,_) :: rest => e * actual rest

def readPath (x : V) : List (G × V) → K
  | [] => 1
  | (e,y) :: rest => edge ρ A B (P x) e (P y) (S y) * readPath y rest

theorem telescope (x : V) (w : List (G × V)) :
    readPath ρ A B P S x w = A * ρ (P x * actual w * (P (finish x w))⁻¹) * A⁻¹ := by
  induction w generalizing x with
  | nil => simp [readPath, actual, finish]
  | cons z w ih =>
    obtain ⟨e,y⟩ := z
    rw [readPath, ih, decode, actual, finish]
    simp only [map_mul, map_inv]
    group

theorem closed (x : V) (w : List (G × V)) (loop : finish x w = x) :
    readPath ρ A B P S x w = (A * ρ (P x)) * ρ (actual w) * (A * ρ (P x))⁻¹ := by
  rw [telescope, loop]
  simp only [map_mul, map_inv]
  group

theorem read_loop {D : Type*} (τ : K → D) (cyclic : ∀ g h, τ (g * h * g⁻¹) = τ h)
    (x : V) (w : List (G × V)) (loop : finish x w = x) :
    τ (readPath ρ A B P S x w) = τ (ρ (actual w)) := by
  rw [closed ρ A B P S x w loop, cyclic]
end Travel

/-! Pointwise realization of left multiplication in the real quaternion basis.
These identities also hold away from the unit sphere. -/
noncomputable section
structure Q where
  r : ℝ
  i : ℝ
  j : ℝ
  k : ℝ

def mul (x y : Q) : Q :=
  ⟨x.r*y.r-x.i*y.i-x.j*y.j-x.k*y.k,
   x.r*y.i+x.i*y.r+x.j*y.k-x.k*y.j,
   x.r*y.j-x.i*y.k+x.j*y.r+x.k*y.i,
   x.r*y.k+x.i*y.j-x.j*y.i+x.k*y.r⟩

def left (x : Q) : Q → Q := mul x

def trace4 (F : Q → Q) :=
  (F ⟨1,0,0,0⟩).r + (F ⟨0,1,0,0⟩).i +
  (F ⟨0,0,1,0⟩).j + (F ⟨0,0,0,1⟩).k

theorem left_action (x y v : Q) : left (mul x y) v = left x (left y v) := by
  simp only [left, mul, Q.mk.injEq]
  constructor
  · ring
  constructor
  · ring
  constructor <;> ring

theorem left_trace (x : Q) : trace4 (left x) = 4 * x.r := by
  simp [trace4, left, mul]
  ring
end

#print axioms decode
#print axioms reverse_edge
#print axioms join
#print axioms telescope
#print axioms closed
#print axioms read_loop
#print axioms left_action
#print axioms left_trace
end Banks
