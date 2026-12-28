import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! Review 20. Off with which row? The endpoint choice in Dodgson's linear solver.
    Zero-based rows. The last column of an augmented system is the constant. -/
namespace OffWithWhichRow
open Matrix

variable {K : Type*} [Field K] {n : ℕ}

def middle (i : Fin n) : Fin (n+2) := i.castSucc.succ

/-- If the square and its central minor are invertible, at least one
last-column-aligned child has nonzero determinant. No condensation identity assumed. -/
theorem endpoints (A : Matrix (Fin (n+2)) (Fin (n+2)) K)
    (whole : A.det ≠ 0) (core : (A.submatrix middle middle).det ≠ 0) :
    (A.submatrix Fin.castSucc Fin.succ).det ≠ 0 ∨
    (A.submatrix Fin.succ Fin.succ).det ≠ 0 := by
  by_contra bad
  push Not at bad
  have h0 : A.adjugate 0 0 = 0 := by
    rw [adjugate_fin_succ_eq_det_submatrix]
    simp only [Fin.succAbove_zero, bad.2, mul_zero]
  have hl : A.adjugate 0 (Fin.last (n+1)) = 0 := by
    rw [adjugate_fin_succ_eq_det_submatrix]
    simp only [Fin.succAbove_zero, Fin.succAbove_last, bad.1, mul_zero]
  have cut (j : Fin (n+2)) :
      (∑ i : Fin n, A.adjugate 0 (middle i) * A (middle i) j) =
      (A.det • (1 : Matrix (Fin (n+2)) (Fin (n+2)) K)) 0 j := by
    rw [← adjugate_mul, Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_castSucc]
    simp only [middle, Fin.succ_last, h0, hl, zero_mul, zero_add, add_zero]
  let w : Fin n → K := fun i => A.adjugate 0 (middle i)
  have ker : w ᵥ* A.submatrix middle middle = 0 := by
    funext j
    change (∑ i : Fin n, A.adjugate 0 (middle i) * A (middle i) (middle j)) = 0
    rw [cut]
    simp [middle, eq_comm]
  have inv := (A.submatrix middle middle).isUnit_iff_isUnit_det.mpr (isUnit_iff_ne_zero.mpr core)
  have zero : w = 0 := Matrix.vecMul_injective_of_isUnit inv (ker.trans (Matrix.zero_vecMul _).symm)
  have gone (i : Fin n) : A.adjugate 0 (middle i) = 0 := congrFun zero i
  have eq := cut 0
  simp only [gone, zero_mul, Finset.sum_const_zero, Matrix.smul_apply, smul_eq_mul,
    Matrix.one_apply_eq, mul_one] at eq
  exact whole eq.symm

/-- A square window of a table, in zero-based coordinates. Only entries in
bounds are inspected. For the augmented table the width is N+1. -/
def square (f : ℕ → ℕ → K) (i j k : ℕ) : Matrix (Fin k) (Fin k) K :=
  Matrix.of fun r c => f (r.val + i) (c.val + j)

/-- All solid square minors strictly inside the augmented table are nonzero.
The empty minor is 1. No condition on the four edges is required. -/
def clear (f : ℕ → ℕ → K) (N : ℕ) : Prop :=
  ∀ i j k : ℕ, 0 < i → 0 < j → i+k < N → j+k ≤ N → (square f i j k).det ≠ 0

/-- The next coefficient determinant after t removals, of which i were at the top. -/
def pivot (f : ℕ → ℕ → K) (N t i : ℕ) := (square f i t (N-t)).det

/-- The first safe end can be selected using two minors from the original table. -/
theorem first_choice (f : ℕ → ℕ → K)
    (whole : (square f 0 0 (n+2)).det ≠ 0) (h : clear f (n+2)) :
    pivot f (n+2) 1 0 ≠ 0 ∨ pivot f (n+2) 1 1 ≠ 0 := by
  apply endpoints (square f 0 0 (n+2)) whole
  exact h 1 1 n (by decide) (by decide) (by omega) (by omega)

/-- After removing at least one equation at each end, every remaining
contiguous choice with the given offset has an already checked pivot. -/
theorem inside {N t i : ℕ} {f : ℕ → ℕ → K} (h : clear f N)
    (top : 0 < i) (bottom : i < t) (room : t ≤ N) : pivot f N t i ≠ 0 :=
  h i t (N-t) top (by omega) (by omega) (by omega)

/-- Updating constants after substitution cannot introduce a new interior
divisor. No constraint is placed on the new constant column. -/
theorem inherited {N t r : ℕ} {f g : ℕ → ℕ → K} (h : clear f N)
    (rows : r ≤ t) (room : t ≤ N)
    (coefficients : ∀ i j, i < N-t → j < N-t → g i j = f (i+r) (j+t)) :
    clear g (N-t) := by
  intro i j k hi hj hr hc
  have eq : square g i j k = square f (i+r) (j+t) k := by
    ext u v
    simp only [square, Matrix.of_apply]
    rw [coefficients (u.val+i) (v.val+j) (by omega) (by omega)]
    simp only [Nat.add_assoc]
  rw [eq]
  exact h (i+r) (j+t) k (by omega) (by omega) (by omega) (by omega)

/-- True discards the top equation, false the bottom one. A path is a
function on steps. Only its first N-1 values matter. -/
def tops (path : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | t+1 => tops path t + if path t then 1 else 0

def safe (f : ℕ → ℕ → K) (N : ℕ) (path : ℕ → Bool) : Prop :=
  ∀ t, t < N → pivot f N t (tops path t) ≠ 0

theorem after_turn (path : ℕ → Bool) (h : path 1 = !path 0) (t : ℕ) :
    0 < tops path (t+2) ∧ tops path (t+2) < t+2 := by
  induction t with
  | zero => cases hb : path 0 <;> simp [tops, h, hb]
  | succ t ih =>
    rw [show t+1+2 = (t+2)+1 by omega, tops]
    split <;> omega

/-- One binary choice suffices. Use its opposite at step 2, then continue
arbitrarily. This statement quantifies over actual minors of every field matrix. -/
theorem turn (f : ℕ → ℕ → K)
    (whole : (square f 0 0 (n+2)).det ≠ 0) (h : clear f (n+2)) :
    ∃ b : Bool, ∀ path : ℕ → Bool, path 0 = b → path 1 = !b → safe f (n+2) path := by
  have first : ∃ b : Bool, pivot f (n+2) 1 (if b then 1 else 0) ≠ 0 := by
    rcases first_choice f whole h with h₁ | h₁
    · exact ⟨false,h₁⟩
    · exact ⟨true,h₁⟩
  obtain ⟨b, hb⟩ := first
  refine ⟨b, ?_⟩
  intro path h0 h1 t ht
  match t with
  | 0 => exact whole
  | 1 => simpa [tops, h0] using hb
  | u+2 =>
    have hh := after_turn path (by rw [h0,h1]) u
    exact inside h hh.1 hh.2 ht.le

#print axioms endpoints
#print axioms first_choice
#print axioms inside
#print axioms inherited
#print axioms after_turn
#print axioms turn
end OffWithWhichRow

