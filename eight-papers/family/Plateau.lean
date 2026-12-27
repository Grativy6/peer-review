import Mathlib.Data.Nat.Basic
import Mathlib.Tactic.Linarith

/-! Paper 3, Theorem 52.21. A standalone check of the integer length
calculation after the two finite lists of exponents are given. -/
namespace Plateau

def trunc (m : ℕ) : List ℕ → ℕ
  | [] => 0
  | e::es => min m e + trunc m es

def above (m : ℕ) : List ℕ → ℕ
  | [] => 0
  | e::es => (if m < e then 1 else 0) + above m es

def lengthAt (r : ℕ) (a b : List ℕ) (m : ℕ) := m*r + trunc m a + trunc m b

theorem next_trunc (m : ℕ) (xs : List ℕ) :
    trunc (m+1) xs = trunc m xs + above m xs := by
  induction xs with
  | nil => rfl
  | cons e es ih =>
    simp only [trunc,above,ih]
    split <;> omega

theorem next_length (r : ℕ) (a b : List ℕ) (m : ℕ) :
    lengthAt r a b (m+1) = lengthAt r a b m + r + above m a + above m b := by
  unfold lengthAt
  rw [next_trunc,next_trunc,Nat.succ_mul]
  omega

theorem bounded (m : ℕ) (a : List ℕ) :
    above m a = 0 ↔ ∀ e ∈ a, e ≤ m := by
  induction a with
  | nil => simp [above]
  | cons e es ih =>
    simp [above,ih]

theorem criterion (r : ℕ) (a b : List ℕ) (m : ℕ) :
    lengthAt r a b (m+1) = lengthAt r a b m ↔
    r=0 ∧ (∀ e ∈ a, e ≤ m) ∧ (∀ e ∈ b, e ≤ m) := by
  rw [next_length,← bounded,← bounded]
  omega

theorem eventually_flat (r : ℕ) (a b : List ℕ) :
    (∃ m, lengthAt r a b (m+1) = lengthAt r a b m) ↔ r = 0 := by
  constructor
  · rintro ⟨m,h⟩; exact ((criterion ..).mp h).1
  · intro h
    have ex (xs : List ℕ) : ∃ m, ∀ e ∈ xs, e ≤ m := by
      induction xs with
      | nil => exact ⟨0,by simp⟩
      | cons x xs ih =>
        obtain ⟨m,hx⟩ := ih
        refine ⟨m+x,?_⟩
        intro e he
        rcases List.mem_cons.mp he with rfl | he'
        · omega
        · exact le_trans (hx e he') (by omega)
    obtain ⟨i,hi⟩ := ex a
    obtain ⟨j,hj⟩ := ex b
    exact ⟨i+j,(criterion ..).mpr ⟨h,fun e he => le_trans (hi e he) (by omega),
      fun e he => le_trans (hj e he) (by omega)⟩⟩

theorem indistinguishable (N : ℕ) :
    (∀ m ≤ N, lengthAt 1 [] [] m = lengthAt 0 [N] [] m) ∧
    lengthAt 1 [] [] (N+1) ≠ lengthAt 0 [N] [] (N+1) := by
  simp [lengthAt,trunc]

theorem no_prefix_reader (N : ℕ) :
    ¬ ∃ read : (Fin (N+1) → ℕ) → Prop, ∀ r a b,
      (read (fun i => lengthAt r a b i.val) ↔ r=0) := by
  rintro ⟨read,h⟩
  have k : (fun i : Fin (N+1) => lengthAt 1 [] [] i.val) =
      (fun i => lengthAt 0 [N+1] [] i.val) := by
    funext i
    exact (indistinguishable (N+1)).1 i.val i.isLt.le
  have a := h 1 [] []
  rw [k] at a
  exact Nat.one_ne_zero (a.mp ((h 0 [N+1] []).mpr rfl))

theorem two_lists (r m : ℕ) (a b : List ℕ) :
    lengthAt r a b m = lengthAt r b a m := by unfold lengthAt;omega

#print axioms next_length
#print axioms criterion
#print axioms eventually_flat
#print axioms indistinguishable
#print axioms no_prefix_reader
#print axioms two_lists
end Plateau
