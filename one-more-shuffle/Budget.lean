import CardRank
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! A word seen from the selected card, and a deterministic top-k certificate. -/
open Finset
namespace CardRank

/-- Rebase a letter after choosing a pivot. The shift includes the wrap bit. -/
def rebase (a shift c : ℤ) := if c < shift then c - shift + a else c - shift

theorem rebase_ok (a shift c : ℤ) (hs : 0 ≤ shift ∧ shift ≤ a)
    (hc : 0 ≤ c ∧ c < a) :
    0 ≤ rebase a shift c ∧ rebase a shift c < a ∧
    rebase a (a-shift) (rebase a shift c) = c := by
  unfold rebase
  split_ifs <;> omega

/-- Subtract pivot key un + p from cn + p + j - wrap*n.
The resulting key, read cyclically, is an ordinary new digit followed by j. -/
theorem key_rotation (n a u c j wrap : ℤ) (hj : 0 < j ∧ j < n)
    (hu : 0 ≤ u ∧ u < a) (hc : 0 ≤ c ∧ c < a) (hb : 0 ≤ wrap ∧ wrap ≤ 1) :
    let k := rebase a (u+wrap) c * n + j
    0 < k ∧ k < a*n ∧
    (k = (c-u-wrap)*n + j ∨ k = (c-u-wrap)*n + j + a*n) := by
  obtain ⟨lo,hi,_⟩ := rebase_ok a (u+wrap) c (by omega) hc
  dsimp
  refine ⟨by nlinarith [mul_nonneg lo hj.1.le], ?_, ?_⟩
  · have h : rebase a (u+wrap) c + 1 ≤ a := by omega
    nlinarith [mul_le_mul_of_nonneg_right h hj.1.le]
  · unfold rebase
    split
    · right; ring
    · left; ring

variable {C : Type} [Fintype C]

theorem total_gap (next : Equiv.Perm C) (n : ℤ) (p : C → ℤ) :
    ∑ j, gap n (p j) (p (next j)) = n * wind next p := by
  simp only [gap, wind, sum_add_distrib, sum_sub_distrib, ← mul_sum,
    Equiv.sum_comp next p, sub_self, zero_add]

theorem total_score (next : Equiv.Perm C) (n : ℤ) (p : C → ℤ) :
    ∑ j, score next n p j = 2*n*wind next p - (Fintype.card C : ℤ) := by
  have h := Equiv.sum_comp next.symm (fun j => gap n (p j) (p (next j)))
  simp only [Equiv.apply_symm_apply] at h
  simp only [score, sum_sub_distrib, sum_add_distrib, h, total_gap,
    sum_const, card_univ, nsmul_eq_mul]
  ring

/-- Even the least favorable tie order must pick i. -/
theorem must_pick [DecidableEq C] (v : C → ℤ) (priority : C → ℕ) (i : C) (k : ℕ)
    (positive : ∀ j, 1 ≤ v j)
    (budget : (∑ j, (v j - 1)) < (↑k + 1) * (v i - 1)) :
    (ahead v priority i).card < k := by
  let s := insert i (ahead v priority i)
  have he : i ∉ ahead v priority i := by simp [ahead]
  have hc : s.card = (ahead v priority i).card + 1 := card_insert_of_notMem he
  have h : (↑s.card : ℤ) * (v i - 1) ≤ ∑ j, (v j - 1) := by
    calc
      _ = ∑ _j ∈ s, (v i - 1) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ j ∈ s, (v j - 1) := by
        refine sum_le_sum ?_
        intro j hj
        simp only [s, mem_insert, ahead, mem_filter] at hj
        rcases hj with rfl | ⟨_, h⟩
        · exact le_rfl
        · omega
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ s) (by
        intro j _ _
        exact sub_nonneg.mpr (positive j))
  by_contra! bad
  have h' : (↑k : ℤ) + 1 ≤ ↑s.card := by omega
  exact (not_lt.mpr (le_trans (mul_le_mul_of_nonneg_right h'
    (sub_nonneg.mpr (positive i))) h)) budget

/-- Apply the budget with the two endpoints of the anchored word.
The letter span b bounds the initial winding. -/
theorem guaranteed [DecidableEq C] (next : Equiv.Perm C) (p : C → ℤ)
    (n : ℤ) (hn : n = (Fintype.card C : ℤ)) (hp : Legal n p)
    (free : ∀ j, next j ≠ j) (priority : C → ℕ) (i : C) (k : ℕ)
    (cap : ℤ) (hw : wind next p ≤ cap)
    (test : 2*n*(cap-1) < (↑k+1) * (score next n p i - 1)) :
    (ahead (score next n p) priority i).card < k := by
  apply must_pick
  · intro j
    have d (u : C) := (gap_bounds (hp.1 u) (hp.1 (next u)) (hp.2.ne (Ne.symm (free u)))).1
    have d' := d (next.symm j)
    rw [Equiv.apply_symm_apply] at d'
    unfold score
    have := d j
    omega
  · rw [sum_sub_distrib, total_score, sum_const, card_univ, nsmul_eq_mul]
    have h : 0 ≤ n := by omega
    nlinarith [mul_le_mul_of_nonneg_left hw h]

/-- 52 cards, three riffles, 26 guesses, middle crossed on both sides.
Strictly more than 92.67 percent from the two-extreme event alone. -/
theorem simple_three : 9267 * 16^51 < 10000 * (16^51 + 14^51 - 2 * 15^51 : ℕ) := by
  decide

theorem simple_two : 9977 * 8^51 < 10000 * (8^51 + 6^51 - 2 * 7^51 : ℕ) := by
  decide

end CardRank
