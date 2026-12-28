import Endpoints
import Mathlib.Tactic.IntervalCases

/-! Two integer systems, viewed over the rationals. True identifies system A.
    In a path, true removes the top row. The constants are on the left. -/
namespace OffWithWhichRow
open Matrix

def twin (A : Bool) : ℕ → ℕ → ℚ
  | 0,0 => if A then 2 else 1
  | 0,1 => if A then 1 else 2
  | 0,2 | 0,3 => 1
  | 0,4 => -8
  | 1,0 | 1,1 | 1,2 | 1,3 => 1
  | 1,4 => -7
  | 2,0 => 3
  | 2,1 => 2
  | 2,2 => 3
  | 2,3 => 4
  | 2,4 => -23
  | 3,0 => if A then 1 else 2
  | 3,1 => if A then 3 else 2
  | 3,2 => 3
  | 3,3 => 4
  | 3,4 => -22
  | _,_ => 0

/-- The two terminal determinants, as in the paper's augmented method. -/
def pair (f : ℕ → ℕ → ℚ) :=
  ((square f 0 0 4).det, (square f 0 1 4).det)

set_option maxHeartbeats 800000 in
theorem same_pair (a : Bool) : pair (twin a) = (1,1) := by
  cases a <;> unfold pair <;>
    simp only [det_succ_row_zero (n := 3), Fin.sum_univ_succ, Finset.univ_eq_empty,
      Finset.sum_empty, det_fin_three] <;> decide +kernel

theorem clear_twin (a : Bool) : clear (twin a) 4 := by
  intro i j k hi hj hr hc
  have hk : k = 0 ∨ k = 1 ∨ k = 2 := by omega
  rcases hk with h | h | h <;> subst k
  · simp
  · have ii : i ≤ 2 := by omega
    have jj : j ≤ 3 := by omega
    interval_cases i <;> interval_cases j <;> cases a <;> decide +kernel
  · have ii : i ≤ 1 := by omega
    have jj : j ≤ 2 := by omega
    interval_cases i
    interval_cases j <;> cases a <;> decide +kernel

theorem pivots (a : Bool) :
    (pivot (twin a) 4 1 0, pivot (twin a) 4 1 1) = (if a then (0,1) else (1,0)) ∧
    (pivot (twin a) 4 2 0, pivot (twin a) 4 2 1, pivot (twin a) 4 2 2) = (0,1,0) := by
  cases a <;> decide +kernel

/-- Retain the terminal pair, every RHS, and every interior divisor in order. -/
abbrev Receipt := (ℚ × ℚ) × List ℚ × List ℚ

def receipt (f : ℕ → ℕ → ℚ) : Receipt :=
  (pair f, [-f 0 4, -f 1 4, -f 2 4, -f 3 4],
    [f 1 1, f 1 2, f 1 3, f 2 1, f 2 2, f 2 3,
      (square f 1 1 2).det, (square f 1 2 2).det])

theorem same_receipt (a : Bool) :
    receipt (twin a) = ((1,1),[8,7,23,22],[1,1,1,2,3,4,1,1]) := by
  unfold receipt
  rw [same_pair]
  cases a <;> decide +kernel

theorem exactly_two (a : Bool) (path : ℕ → Bool) :
    safe (twin a) 4 path ↔ path 0 = a ∧ path 1 = !a := by
  constructor
  · intro h
    have h1 := h 1 (by decide)
    have h2 := h 2 (by decide)
    revert h1 h2
    cases a <;> cases hp : path 0 <;> cases hq : path 1 <;>
      simp only [tops,hp,hq] <;> decide +kernel
  · rintro ⟨h0,h1⟩ t ht
    match t with
    | 0 =>
      have e := congrArg Prod.fst (same_pair a)
      change (square (twin a) 0 0 4).det = 1 at e
      exact ne_of_eq_of_ne e one_ne_zero
    | 1 => simp only [tops,h0]; cases a <;> decide +kernel
    | u+2 =>
      have hh := after_turn path (by rw [h0,h1]) u
      exact inside (clear_twin a) hh.1 hh.2 ht.le

theorem no_reader (reader : Receipt → ℕ → Bool) :
    ¬ ∀ a, safe (twin a) 4 (reader (receipt (twin a))) := by
  intro h
  have f := ((exactly_two false _).mp (h false)).1
  have t := ((exactly_two true _).mp (h true)).1
  rw [same_receipt] at f t
  exact Bool.false_ne_true (f.symm.trans t)

/-- Read one additional zero test, already available in the penultimate table. -/
def bit (f : ℕ → ℕ → ℚ) : Bool := decide (pivot f 4 1 0 = 0)

theorem one_bit (a : Bool) : bit (twin a) = a := by
  cases a <;> decide +kernel

theorem restored (a : Bool) (tail : ℕ → Bool) :
    safe (twin a) 4 (fun i => if i = 0 then bit (twin a) else
      if i = 1 then !(bit (twin a)) else tail i) := by
  rw [exactly_two]
  simp [one_bit]

#print axioms same_receipt
#print axioms exactly_two
#print axioms no_reader
#print axioms one_bit
#print axioms restored

#print axioms same_pair
#print axioms clear_twin
#print axioms pivots
end OffWithWhichRow

