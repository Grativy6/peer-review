import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! The moved card and its rivals, using the linear slots of a fixed
remaining deck. All indices start at zero. No probabilistic hypotheses. -/
open Finset
namespace CardRank

def put (s r : ℤ) := if r < s then r else r+1
def down (a b : ℤ) : ℤ := if b < a then 1 else 0
def gap (n a b : ℤ) := b - a + n * down a b

theorem put_order (s a b : ℤ) : down (put s a) (put s b) = down a b := by
  unfold put down
  split_ifs <;> omega

theorem fixed_bound (n s t a b : ℤ) :
    gap n (put t a) (put t b) - gap n (put s a) (put s b) ≤ 1 := by
  unfold gap
  rw [put_order, put_order]
  unfold put
  split_ifs <;> omega

theorem gap_bounds {n a b : ℤ} (ha : 0 ≤ a ∧ a < n) (hb : 0 ≤ b ∧ b < n)
    (hne : a ≠ b) : 1 ≤ gap n a b ∧ gap n a b ≤ n - 1 := by
  unfold gap down
  split <;> simp <;> omega

def localWind (s a b : ℤ) := down (put s a) s + down s (put s b)

theorem local_bound (s t a b : ℤ) : localWind t a b - localWind s a b ≤ 1 := by
  unfold localWind down put
  split_ifs <;> omega

theorem marked_eq (n s a b : ℤ) :
    gap n (put s a) s + gap n s (put s b) - 1 =
    b - a + (n-1) * localWind s a b := by
  have h : put s b - put s a - 1 = b - a - localWind s a b := by
    unfold localWind down put
    split_ifs <;> omega
  unfold gap
  unfold localWind at *
  linear_combination h

variable {C : Type} [DecidableEq C]

def pos (i : C) (rank : C → ℤ) (s : ℤ) (j : C) : ℤ :=
  if j = i then s else put s (rank j)

def score (next : Equiv.Perm C) (n : ℤ) (p : C → ℤ) (j : C) :=
  gap n (p (next.symm j)) (p j) + gap n (p j) (p (next j)) - 1

/-- Legal linear locations for a circular deck cut at any fixed gap. -/
def Legal (n : ℤ) (p : C → ℤ) := (∀ j, 0 ≤ p j ∧ p j < n) ∧ Function.Injective p

theorem rival (next : Equiv.Perm C) (n : ℤ) (hn : 3 ≤ n)
    (i j : C) (rank : C → ℤ) (s t : ℤ) (hs : Legal n (pos i rank s))
    (ht : Legal n (pos i rank t)) (hj : j ≠ i)
    (distinct : next.symm j ≠ next j) :
    score next n (pos i rank t) j - score next n (pos i rank s) j ≤ n - 1 := by
  have tight (u v : C) (hu : u ≠ i) (hv : v ≠ i) :
      gap n (pos i rank t u) (pos i rank t v) -
      gap n (pos i rank s u) (pos i rank s v) ≤ 1 := by
    simp only [pos, if_neg hu, if_neg hv]
    exact fixed_bound ..
  have loose (u v : C) (h : u ≠ v) :
      gap n (pos i rank t u) (pos i rank t v) -
      gap n (pos i rank s u) (pos i rank s v) ≤ n-2 := by
    have a := gap_bounds (hs.1 u) (hs.1 v) (hs.2.ne h)
    have b := gap_bounds (ht.1 u) (ht.1 v) (ht.2.ne h)
    omega
  unfold score
  by_cases left : next.symm j = i
  · have a := loose (next.symm j) j (by rw [left]; exact Ne.symm hj)
    have b := tight j (next j) hj (by rw [← left]; exact Ne.symm distinct)
    omega
  · have a := tight (next.symm j) j left hj
    by_cases right : next j = i
    · have b := loose j (next j) (by rw [right]; exact hj)
      omega
    · have b := tight j (next j) hj right
      omega

variable [Fintype C]

def wind (next : Equiv.Perm C) (p : C → ℤ) : ℤ := ∑ j, down (p j) (p (next j))

theorem wind_change (next : Equiv.Perm C) (i : C) (rank : C → ℤ) (s t : ℤ)
    (left : next.symm i ≠ i) (right : next i ≠ i) :
    wind next (pos i rank t) - wind next (pos i rank s) =
    localWind t (rank (next.symm i)) (rank (next i)) -
    localWind s (rank (next.symm i)) (rank (next i)) := by
  let delta (j : C) := down (pos i rank t j) (pos i rank t (next j)) -
    down (pos i rank s j) (pos i rank s (next j))
  have h (j : C) : delta j = (if j = i then delta i else 0) +
      (if j = next.symm i then delta (next.symm i) else 0) := by
    by_cases a : j = i
    · subst j; simp [Ne.symm left]
    by_cases b : j = next.symm i
    · subst j; simp [left]
    have c : next j ≠ i := fun h' => b (next.eq_symm_apply.mpr h')
    simp [delta, pos, a, b, c, put_order]
  unfold wind
  rw [← sum_sub_distrib]
  change ∑ j, delta j = _
  rw [sum_congr rfl (fun j _ => h j)]
  rw [sum_add_distrib]
  simp [delta, localWind, pos, left, right]
  ring

theorem marked_jump (next : Equiv.Perm C) (n : ℤ) (i : C) (rank : C → ℤ)
    (s t : ℤ) (left : next.symm i ≠ i) (right : next i ≠ i) :
    score next n (pos i rank t) i - score next n (pos i rank s) i =
    (n-1) * (wind next (pos i rank t) - wind next (pos i rank s)) := by
  rw [wind_change next i rank s t left right]
  simp only [score, pos, if_true, if_neg left, if_neg right, marked_eq]
  ring

/-- Smaller priority numbers win ties. The same order is used on both decks. -/
def ahead (v : C → ℤ) (priority : C → ℕ) (i : C) :=
  univ.filter fun j => v i < v j ∨ (v i = v j ∧ priority j < priority i)

theorem rank_improves (next : Equiv.Perm C) (n : ℤ) (hn : 3 ≤ n)
    (i : C) (rank : C → ℤ) (s t : ℤ) (hs : Legal n (pos i rank s))
    (ht : Legal n (pos i rank t)) (free : ∀ j, next j ≠ j)
    (distinct : ∀ j, next.symm j ≠ next j) (priority : C → ℕ)
    (up : wind next (pos i rank s) < wind next (pos i rank t)) :
    (ahead (score next n (pos i rank t)) priority i).card ≤
    (ahead (score next n (pos i rank s)) priority i).card := by
  have left : next.symm i ≠ i := fun h => free i (by rw [← h, next.apply_symm_apply, h])
  have h := marked_jump next n i rank s t left (free i)
  have bound := local_bound s t (rank (next.symm i)) (rank (next i))
  rw [← wind_change next i rank s t left (free i)] at bound
  rw [show wind next (pos i rank t) - wind next (pos i rank s) = 1 by omega, mul_one] at h
  apply card_le_card
  intro j hj
  simp only [ahead, mem_filter, mem_univ, true_and] at hj ⊢
  by_cases same : j = i
  · subst j; omega
  have b := rival next n hn i j rank s t hs ht same (distinct j)
  omega

end CardRank
