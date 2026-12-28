import Endpoints
import Mathlib.Data.Fintype.Pi

/-! Counting all top/bottom histories. Step 0 uses a zero test, step 1
    takes the opposite end and all later steps are independent choices. -/
namespace OffWithWhichRow
open Matrix

variable {K : Type*} [Field K] {n : ℕ}

theorem by_test (f : ℕ → ℕ → K)
    (whole : (square f 0 0 (n+2)).det ≠ 0) (h : clear f (n+2))
    (path : ℕ → Bool)
    (initial : path 0 = true ↔ pivot f (n+2) 1 0 = 0)
    (next : path 1 = !path 0) :
    safe f (n+2) path := by
  intro t ht
  match t with
  | 0 => exact whole
  | 1 =>
    by_cases hz : pivot f (n+2) 1 0 = 0
    · have other := (first_choice f whole h).resolve_left (not_not.mpr hz)
      simpa [tops, initial.mpr hz] using other
    · have hb : path 0 = false := by
        cases ha : path 0
        · rfl
        · exact (hz (initial.mp ha)).elim
      simpa [tops,hb] using hz
  | u+2 =>
    have hh := after_turn path next u
    exact inside h hh.1 hh.2 ht.le

/-- A schedule of n+2 choices for n+3 equations. -/
abbrev Schedule (n : ℕ) := Fin (n+2) → Bool

def extend (s : Schedule n) (i : ℕ) : Bool := if h : i < n+2 then s ⟨i,h⟩ else false

def winners (n : ℕ) (f : ℕ → ℕ → K) :=
  {s : Schedule n // safe f (n+3) (extend s)}

def beginWith (b : Bool) (tail : Fin n → Bool) : Schedule n :=
  Fin.cons b (Fin.cons (!b) tail)

/-- At least 2^n of 2^(n+2) schedules succeed for n+3 equations. -/
theorem quarter (f : ℕ → ℕ → K)
    (whole : (square f 0 0 (n+3)).det ≠ 0) (h : clear f (n+3)) :
    2^n ≤ Nat.card (winners n f) := by
  classical
  obtain ⟨b,good⟩ := turn f whole h
  let inject (u : Fin n → Bool) : winners n f :=
    ⟨beginWith b u, good _ (by simp [extend, beginWith]) (by simp [extend,beginWith])⟩
  have inj : Function.Injective inject := by
    intro u v eq
    have eq' : beginWith b u = beginWith b v := congrArg Subtype.val eq
    funext i
    simpa [beginWith] using congrFun eq' i.succ.succ
  haveI : Finite (winners n f) := by unfold winners; infer_instance
  have hh := Nat.card_le_card_of_injective inject inj
  simpa [Nat.card_eq_fintype_card, Fintype.card_fun] using hh

#print axioms by_test
#print axioms quarter
end OffWithWhichRow

