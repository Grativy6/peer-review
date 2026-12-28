import Mathlib.NumberTheory.Real.GoldenRatio
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
GOLD v0.1, section 6.1, after Theorem 3, and PAL 2.4-T paragraph 1412.
The angle is in radians. Exact values use mathematical reals.
The public origin of these definitions is Christopher D. Pang, GOLD v0.1.
-/
noncomputable section
namespace Review18.Gold
open Real

def axis (b : ℝ) (n : ℕ) : ℤ := ⌊6 * (n : ℝ) * b + 1/2⌋
def error (b : ℝ) (k : ℕ → ℤ) (n : ℕ) : ℝ :=
  2 * Real.pi * (n : ℝ) * b - (Real.pi / 3) * (k n : ℝ)

theorem error_injective (b : ℝ) (hb : Irrational b) (k : ℕ → ℤ) :
    Function.Injective (error b k) := by
  intro n m he
  by_contra h
  have hn : (6 : ℤ) * ((n : ℤ) - (m : ℤ)) ≠ 0 := by omega
  apply (hb.intCast_mul hn).ne_int (k n - k m)
  apply mul_left_cancel₀ Real.pi_ne_zero
  unfold error at he
  push_cast
  linarith [he]

/-- An integral phase shift changes the nearest integer by exactly six times that shift. -/
theorem axis_shift (b : ℝ) (d : ℕ) (a : ℤ) (h : (d : ℝ) * b = a) (n : ℕ) :
    axis b (n + d) = axis b n + 6 * a := by
  unfold axis
  rw [← Int.floor_add_intCast]
  congr 1
  push_cast
  linarith

theorem rational_period (b : ℝ) (d : ℕ) (a : ℤ) (h : (d : ℝ) * b = a) (n : ℕ) :
    error b (axis b) (n + d) = error b (axis b) n ∧
    axis b (n + d) % 6 = axis b n % 6 := by
  unfold error
  rw [axis_shift b d a h]
  constructor
  · push_cast
    linarith [congrArg (fun x : ℝ => Real.pi * x) h]
  · omega

/-- The converse uses the prescribed integer rounding. It works even
    when only the strictly positive indices n+1 are admitted. -/
theorem residual_iff (b : ℝ) :
    Function.Injective (fun n : ℕ => error b (axis b) (n+1)) ↔ Irrational b := by
  constructor
  · intro hinj
    by_contra h
    obtain ⟨q, hq⟩ := exists_rat_of_not_irrational h
    have den : (q.den : ℝ) ≠ 0 := by exact_mod_cast q.den_ne_zero
    have he : (q.den : ℝ) * b = (q.num : ℝ) := by
      rw [hq, Rat.cast_def, mul_comm, div_mul_cancel₀ _ den]
    have step := (rational_period b q.den q.num he 1).1
    rw [Nat.add_comm 1] at step
    have eq : q.den = 0 := hinj (a₁ := q.den) (a₂ := 0) step
    exact q.den_ne_zero eq
  · intro h n m he
    exact Nat.succ.inj (error_injective b h (axis b) he)

def beta : ℝ := (Real.goldenRatio ^ 2)⁻¹
theorem beta_irrational : Irrational beta := by
  unfold beta
  rw [Real.goldenRatio_sq]
  simpa using (Real.goldenRatio_irrational.add_natCast 1).inv

theorem gold_index : Function.Injective (error beta (axis beta)) :=
  error_injective _ beta_irrational _

/-- An extensional decoder on the reachable exact residuals. No numerical
    equality test or effective modulus is claimed. -/
theorem exact_left_inverse :
    Function.LeftInverse (Function.invFun (error beta (axis beta))) (error beta (axis beta)) :=
  Function.leftInverse_invFun gold_index

theorem finite_labels_fail {T : Type} [Finite T] (read : ℕ → T) :
    ¬ ∃ decoder : T → ℕ, ∀ n, decoder (read (n+1)) = n+1 := by
  rintro ⟨d,h⟩
  apply not_injective_infinite_finite (fun n : ℕ => read (n+1))
  intro n m e
  exact Nat.succ.inj ((h n).symm.trans ((congrArg d e).trans (h m)))

#print axioms error_injective
#print axioms axis_shift
#print axioms rational_period
#print axioms residual_iff
#print axioms beta_irrational
#print axioms gold_index
#print axioms exact_left_inverse
#print axioms finite_labels_fail
end Review18.Gold
