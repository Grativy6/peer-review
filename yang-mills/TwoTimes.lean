import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Two observations of a symmetric transfer. Work on the vacuum complement.
A is the visible one-step compression, M the two-step compression, B the
component leaving the visible subspace, D the hidden compression. The tests
are on quadratic forms. Complex spaces can be viewed as real inner product
spaces by taking the real part of the inner product. -/
namespace TwoTimes
open scoped RealInnerProductSpace
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]
variable {q r : ℝ} {A M : E → E} {B : E → F} {D : F → F}

def Cap (r : ℝ) (D : F → F) : Prop := ∀ y, ⟪D y, y⟫ ≤ r * ‖y‖^2

def Bound (q : ℝ) (A : E → E) (B : E → F) (D : F → F) : Prop :=
  ∀ x y, ⟪A x,x⟫ + 2 * ⟪B x,y⟫ + ⟪D y,y⟫ ≤ q * (‖x‖^2 + ‖y‖^2)

def Record (q r : ℝ) (A M : E → E) : Prop :=
  ∀ x, ⟪M x,x⟫ - ‖A x‖^2 ≤ (q-r) * (q * ‖x‖^2 - ⟪A x,x⟫)

/-- Self-adjointness of the full transition restricted to a visible input
and its image gives the measured two-step identity. -/
theorem lag (X : E → F → E) (Y : E → F → F)
    (symm : ∀ x y z w, ⟪X x y,z⟫ + ⟪Y x y,w⟫ = ⟪x,X z w⟫ + ⟪y,Y z w⟫)
    (x : E) : ⟪X (X x 0) (Y x 0),x⟫ = ‖X x 0‖^2 + ‖Y x 0‖^2 := by
  simpa [real_inner_self_eq_norm_sq] using symm (X x 0) (Y x 0) x 0

theorem complete (t : ℝ) (z y : F) :
    ‖t • y - z‖^2 = t^2 * ‖y‖^2 - 2*t*⟪z,y⟫ + ‖z‖^2 := by
  rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
    real_inner_smul_left, real_inner_comm y z]
  ring

theorem sufficient (hr : r < q)
    (obs : ∀ x, ⟪M x,x⟫ = ‖A x‖^2 + ‖B x‖^2)
    (test : Record q r A M) (cap : Cap r D) : Bound q A B D := by
  intro x y
  have h := test x
  rw [obs x] at h
  have t := sub_pos.mpr hr
  have h1 := mul_nonneg t.le (sub_nonneg.mpr (cap y))
  have h2 := sq_nonneg ‖(q-r) • y - B x‖
  rw [complete] at h2
  apply le_of_mul_le_mul_left _ t
  linarith only [h,h1,h2]

/-- Exact for the cap alone. The extremal completion need not be a Markov kernel. -/
theorem worst (hr : r < q)
    (obs : ∀ x, ⟪M x,x⟫ = ‖A x‖^2 + ‖B x‖^2) :
    Record q r A M ↔ ∀ D : F → F, Cap r D → Bound q A B D := by
  refine ⟨fun h _ => sufficient hr obs h, ?_⟩
  intro all x
  have cap : Cap r (fun y : F => r • y) := by
    intro y
    simp [real_inner_smul_left]
  let y := (q-r)⁻¹ • B x
  have t := sub_pos.mpr hr
  have zero : (q-r) • y - B x = 0 := by
    dsimp [y]
    rw [smul_smul,mul_inv_cancel₀ t.ne',one_smul,sub_self]
  have st := complete (q-r) (B x) y
  rw [zero,norm_zero,zero_pow (by decide : 2 ≠ 0)] at st
  have h := all _ cap x y
  rw [real_inner_smul_left, real_inner_self_eq_norm_sq] at h
  have hp := mul_nonneg t.le (sub_nonneg.mpr h)
  rw [obs x]
  linarith only [hp,st]

/-- The scalar norm test implies the directional one. α bounds the
visible transfer from above. c is an upper bound on the leakage norm. -/
theorem scalar_implies {α c : ℝ} (hr : r < q)
    (bound : ∀ x, ⟪A x,x⟫ ≤ α * ‖x‖^2)
    (leak : ∀ x, ⟪M x,x⟫ - ‖A x‖^2 ≤ c^2 * ‖x‖^2)
    (test : c^2 ≤ (q-r)*(q-α)) : Record q r A M := by
  intro x
  have h := mul_le_mul_of_nonneg_right test (sq_nonneg ‖x‖)
  have h' := mul_le_mul_of_nonneg_left (bound x) (sub_pos.mpr hr).le
  linarith only [h, h', leak x]

#print axioms scalar_implies
#print axioms lag
#print axioms complete
#print axioms sufficient
#print axioms worst
end TwoTimes

