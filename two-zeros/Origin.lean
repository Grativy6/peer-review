import Monolithic102.Formalized
import Mathlib.Data.Real.Sqrt
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Logic.Equiv.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
Reviewer transcription of M. C. Wright, Consistency Revision 1, §§41–43,
85–86 and 88, on the real line. q is the value put in at the zero
branch, so q = a*s for seed s and gain a = phi^23. The installed ME088
composition accepts this specialization. This is distinct from the old
integer ME086 transition record.
-/
noncomputable section
open Monolithic102 Function
namespace Origin

def phi : ℝ := (1 + Real.sqrt 5)/2
def gain : ℝ := phi ^ 23

theorem gain_gt_one : 1 < gain := by
  have h : 1 < Real.sqrt 5 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5), Real.sqrt_nonneg 5]
  have hp : 1 < phi := by unfold phi; linarith
  exact one_lt_pow₀ hp (by decide : 23 ≠ (0:ℕ))

def start (q x : ℝ) : ℝ := if x = 0 then q else x
def step (a q : ℝ) : ℝ → ℝ :=
  ME088.recursiveRebirth (start q) (fun y => a*y)
def used (x : ℝ) : Bool := if x = 0 then true else false

theorem apply_step (a q x : ℝ) : step a q x = a * start q x := rfl

theorem when_zero (s : ℝ) : step gain (gain*s) 0 = phi^46*s := by
  simp only [apply_step, start, if_true, gain, ← mul_assoc, ← pow_add]

theorem start_ne {q : ℝ} (hq : q ≠ 0) (x : ℝ) : start q x ≠ 0 := by
  unfold start
  split <;> assumption

theorem all_steps {a q : ℝ} (ha : a ≠ 0) (hq : q ≠ 0) (n : ℕ) (x : ℝ) :
    (step a q)^[n+1] x = a^(n+1) * start q x := by
  induction n with
  | zero => simp [apply_step]
  | succ n ih =>
    rw [iterate_succ_apply', ih, apply_step]
    have nz := mul_ne_zero (pow_ne_zero (n+1) ha) (start_ne hq x)
    rw [show start q (a^(n+1)*start q x) = a^(n+1)*start q x from if_neg nz,
      pow_succ]
    ring

/-- The full exceptional fiber, at every strictly positive horizon. -/
theorem two_origins {a q : ℝ} (ha : a ≠ 0) (hq : q ≠ 0) (n : ℕ) (x : ℝ) :
    (step a q)^[n+1] x = a^(n+1)*q ↔ x = 0 ∨ x = q := by
  rw [all_steps ha hq, mul_right_inj' (pow_ne_zero (n+1) ha)]
  by_cases hx : x = 0 <;> simp [start, hx]

def tail (a q x : ℝ) (n : ℕ) := (step a q)^[n+1] x

theorem identical {a q : ℝ} (ha : a ≠ 0) (hq : q ≠ 0) :
    tail a q 0 = tail a q q := by
  funext n
  simp [tail, all_steps ha hq, start, hq]

theorem tail_no_reader {a q : ℝ} (ha : a ≠ 0) (hq : q ≠ 0) :
    ¬ ∃ d : (ℕ → ℝ) → Bool, ∀ x, d (tail a q x) = used x := by
  rintro ⟨d,h⟩
  have e := h 0
  rw [identical ha hq, h] at e
  simp [used,hq] at e

/-- Report only what a strictly positive horizon licenses.
No origin means outside the range. Either origin means genuine ambiguity. -/
inductive Verdict where
  | impossible | ordinary | ambiguous
  deriving DecidableEq, Repr

def classify (a q : ℝ) (n : ℕ) (y : ℝ) :=
  if y = 0 then Verdict.impossible else
  if y = a^(n+1)*q then Verdict.ambiguous else Verdict.ordinary

theorem origin_sound {a q : ℝ} (ha : a ≠ 0) (hq : q ≠ 0) (n : ℕ) (y : ℝ) :
    (classify a q n y = .impossible ↔ ¬ ∃ x, tail a q x n = y) ∧
    (classify a q n y = .ambiguous ↔
      tail a q 0 n = y ∧ tail a q q n = y) ∧
    (classify a q n y = .ordinary ↔
      (∃! x, tail a q x n = y) ∧ tail a q 0 n ≠ y) := by
  have hp := pow_ne_zero (n+1) ha
  have hz : tail a q 0 n = a^(n+1)*q := by simp [tail, all_steps ha hq, start]
  have hc : tail a q q n = a^(n+1)*q := by rw [← identical ha hq]; exact hz
  by_cases hy : y = 0
  · subst y
    have hnone (x : ℝ) : tail a q x n ≠ 0 := by
      rw [tail, all_steps ha hq]
      exact mul_ne_zero hp (start_ne hq x)
    have no : ¬ ∃! x, tail a q x n = 0 := fun ⟨x,h,_⟩ => hnone x h
    simp [classify,no,hnone]
  have ordinary : tail a q (y/a^(n+1)) n = y := by
    rw [tail, all_steps ha hq, start, if_neg (div_ne_zero hy hp), mul_div_cancel₀ _ hp]
  by_cases he : y = a^(n+1)*q
  · have ex : ∃ x, tail a q x n = y := ⟨_,ordinary⟩
    simp [classify,hy,ex,hz,hc,← he]
  · have uniq : ∃! x, tail a q x n = y := by
      refine ⟨_,ordinary,?_⟩
      intro x hx
      have hn : x ≠ 0 := by rintro rfl; exact he (hx.symm.trans hz)
      rw [tail, all_steps ha hq, start, if_neg hn] at hx
      exact (eq_div_iff hp).mpr ((mul_comm _ _).trans hx)
    have ex : ∃ x, tail a q x n = y := ⟨_,ordinary⟩
    simp [classify,hy,he,ex,uniq,hz,Ne.symm he]

def recover (a : ℝ) (n : ℕ) (y : ℝ) (branch : Bool) :=
  if branch then 0 else y / a^(n+1)

theorem one_bit_recovers {a q : ℝ} (ha : a ≠ 0) (hq : q ≠ 0) (n : ℕ) (x : ℝ) :
    recover a n (tail a q x n) (used x) = x := by
  rw [tail, all_steps ha hq]
  by_cases hx : x = 0
  · simp [recover,used,hx]
  · simp [recover,used,start,hx,mul_div_cancel_left₀ _ (pow_ne_zero (n+1) ha)]

/-- A complete criterion: exactly one pair of values must be separated. -/
theorem side_iff {a q : ℝ} (ha : a ≠ 0) (hq : q ≠ 0)
    (n : ℕ) {B : Type} (side : ℝ → B) :
    (∃ d : ℝ → B → ℝ, ∀ x, d (tail a q x n) (side x) = x) ↔ side 0 ≠ side q := by
  classical
  constructor
  · rintro ⟨d,h⟩ eq
    have e := h 0
    rw [identical ha hq, eq, h] at e
    exact hq e
  · intro sep
    refine ⟨fun y b => if y = a^(n+1)*q ∧ b = side 0 then 0 else y/a^(n+1), ?_⟩
    intro x
    by_cases hx : x = 0
    · subst x
      simp [tail, all_steps ha hq, start]
    · have no : ¬(tail a q x n = a^(n+1)*q ∧ side x = side 0) := by
        rintro ⟨h,e⟩
        have eq := ((two_origins ha hq n x).mp h).resolve_left hx
        exact sep (e.symm.trans (congrArg side eq))
      dsimp only
      rw [if_neg no, tail, all_steps ha hq, start, if_neg hx, mul_div_cancel_left₀ _ (pow_ne_zero (n+1) ha)]

theorem no_one_label {a q : ℝ} (ha : a ≠ 0) (hq : q ≠ 0) (n : ℕ)
    {B : Type} [Subsingleton B] (side : ℝ → B) :
    ¬ ∃ d : ℝ → B → ℝ, ∀ x, d (tail a q x n) (side x) = x :=
  fun h => ((side_iff ha hq n side).mp h) (Subsingleton.elim _ _)

theorem zero_seed (a x : ℝ) : step a 0 x = a*x := by
  by_cases h : x = 0 <;> simp [apply_step,start,h]

#print axioms gain_gt_one
#print axioms when_zero
#print axioms all_steps
#print axioms two_origins
#print axioms tail_no_reader
#print axioms origin_sound
#print axioms one_bit_recovers
#print axioms side_iff
#print axioms no_one_label
#print axioms zero_seed
end Origin
