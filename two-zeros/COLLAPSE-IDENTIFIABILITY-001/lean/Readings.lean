import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases

/-!
A finite, strictly positive, real-amplitude specialization of M. C. Wright's
Consistency Revision 1, sections 59-61. The incoming probability equals
the squared amplitude, lambda = 1 and the reward is zero. We test additive
offsets e and b; the page's bullet formatting leaves the signs implicit.
This is our transcription. No import of the author's 4.28 project.
-/
noncomputable section
open Real Finset
namespace Outcome

variable {I : Type} [Fintype I]

structure Input (I : Type) [Fintype I] where
  p : I → ℝ
  cost : I → ℝ
  hp : ∀ i, 0 < p i
  total : ∑ i, p i = 1
  hc : ∀ i, 0 ≤ cost i

def loss (e : ℝ) (x : Input I) (i : I) := -log (x.p i + e) + x.cost i
def best (e : ℝ) (x : Input I) : Finset I :=
  univ.filter fun i => ∀ j, loss e x i ≤ loss e x j
def amp (e : ℝ) (x : Input I) (i : I) :=
  exp (-loss e x i / 2) * √(x.p i)
def raw (e : ℝ) (x : Input I) (i : I) := x.p i * exp (-loss e x i)
def mass (e : ℝ) (x : Input I) := ∑ i, raw e x i
def state (e b : ℝ) (x : Input I) (i : I) := amp e x i / √(mass e x + b)
def report (e b : ℝ) (x : Input I) (i : I) := raw e x i / (mass e x + b)

/-- Give the reader even the intermediate amplitudes, the original
normalizer before the offset, the updated state and the whole output vector. -/
def receipt (e b : ℝ) (x : Input I) :=
  (amp e x, mass e x, state e b x, report e b x)

theorem raw_pos (e : ℝ) (x : Input I) (i : I) : 0 < raw e x i :=
  mul_pos (x.hp i) (exp_pos _)

theorem amp_sq (e : ℝ) (x : Input I) (i : I) : amp e x i ^ 2 = raw e x i := by
  unfold amp raw
  rw [mul_pow, Real.sq_sqrt (x.hp i).le, sq, ← Real.exp_add]
  rw [show -loss e x i / 2 + -loss e x i / 2 = -loss e x i by ring,mul_comm]

theorem amp_eq (e : ℝ) (x : Input I) (i : I) : amp e x i = √(raw e x i) := by
  have h : 0 ≤ amp e x i := mul_nonneg (Real.exp_pos _).le (Real.sqrt_nonneg _)
  rw [← amp_sq, Real.sqrt_sq h]

theorem receipt_eq (e b : ℝ) (x y : Input I) (h : raw e x = raw e y) :
    receipt e b x = receipt e b y := by
  have hA : amp e x = amp e y := by
    funext i
    rw [amp_eq,amp_eq,h]
  have hM : mass e x = mass e y := by unfold mass; rw [h]
  unfold receipt state report
  rw [hA, hM, h]

theorem nonempty_answer [Nonempty I] (e : ℝ) (x : Input I) : (best e x).Nonempty := by
  obtain ⟨i,hi,hm⟩ := exists_min_image univ (loss e x) univ_nonempty
  exact ⟨i,mem_filter.mpr ⟨hi,fun j => hm j (mem_univ _)⟩⟩

theorem sum_rows (e b : ℝ) (x : Input I) :
    ∑ i, report e b x i = mass e x / (mass e x + b) := by
  simp only [report, div_eq_mul_inv, ← Finset.sum_mul, mass]

variable [Nonempty I]

theorem mass_pos (e : ℝ) (x : Input I) : 0 < mass e x :=
  sum_pos (fun i _ => raw_pos e x i) univ_nonempty

theorem state_sq (e b : ℝ) (x : Input I) (hb : 0 ≤ b) (i : I) :
    state e b x i ^ 2 = report e b x i := by
  rw [state, report, div_pow, amp_sq,
      Real.sq_sqrt (add_nonneg (mass_pos e x).le hb)]

theorem unit_iff (e b : ℝ) (x : Input I) (hb : 0 ≤ b) :
    (∑ i, report e b x i) = 1 ↔ b = 0 := by
  rw [sum_rows, div_eq_iff (add_pos_of_pos_of_nonneg (mass_pos e x) hb).ne']
  simp

theorem shortfall (e b : ℝ) (x : Input I) (hb : 0 ≤ b) :
    (∑ i, report e b x i) + b / (mass e x + b) = 1 := by
  rw [sum_rows, ← add_div, div_self (add_pos_of_pos_of_nonneg (mass_pos e x) hb).ne']

/-- The order is exactly restored by dividing by the incoming probabilities. -/
theorem recover_order (e b : ℝ) (x : Input I) (hb : 0 ≤ b) (i j : I) :
    loss e x i ≤ loss e x j ↔ report e b x j / x.p j ≤ report e b x i / x.p i := by
  have hg (u : I) : report e b x u / x.p u = exp (-loss e x u) / (mass e x+b) := by
    rw [report,raw, div_right_comm, mul_div_cancel_left₀ _ (x.hp u).ne']
  rw [hg, hg, div_le_div_iff_of_pos_right (add_pos_of_pos_of_nonneg (mass_pos e x) hb),
    Real.exp_le_exp, neg_le_neg_iff]

#print axioms amp_sq
#print axioms amp_eq
#print axioms sum_rows
#print axioms unit_iff
#print axioms shortfall
#print axioms recover_order
#print axioms receipt_eq
#print axioms nonempty_answer
#print axioms state_sq
end Outcome
