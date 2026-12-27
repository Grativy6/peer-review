import Mathlib.Data.Real.Basic
import Mathlib.Order.Interval.Set.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
The reviewer's local design question. At each node two possible answers
must between them be able to hold any small uncertainty interval WHOLE.
The child sets need not be intervals. No assumptions about their endpoints
or regularity are used for the lower bound.
-/
namespace TwoDoors
open Set

def Bounded (c : ℝ) (S : Set ℝ) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, y-x ≤ c

def Safe (D w : ℝ) (A B : Set ℝ) : Prop :=
  ∀ x y : ℝ, 0 ≤ x → x ≤ y → y ≤ D → y-x ≤ w →
    Icc x y ⊆ A ∨ Icc x y ⊆ B

def Possible (D w c : ℝ) : Prop :=
  ∃ A B, Bounded c A ∧ Bounded c B ∧ Safe D w A B

theorem lower {D w c : ℝ} (hw : 0 ≤ w) (hd : w ≤ D) (can : Possible D w c) :
    D+w ≤ 2*c := by
  obtain ⟨A,B,hA,hB,ok⟩ := can
  have hp := hw.trans hd
  have zero := ok 0 0 le_rfl le_rfl hp (by linarith)
  have top := ok D D hp le_rfl le_rfl (by linarith)
  let l := (D-w)/2
  let r := (D+w)/2
  have hl : 0 ≤ l := by unfold l; linarith
  have hr : r ≤ D := by unfold r; linarith
  have hle : l ≤ r := by unfold l r; linarith
  have middle := ok l r hl hle hr (by unfold l r; linarith)
  have span (S : Set ℝ) (h : Bounded c S) (m : Icc l r ⊆ S)
      (touch : Icc 0 0 ⊆ S ∨ Icc D D ⊆ S) : D+w ≤ 2*c := by
    rcases touch with a|b
    · have := h 0 (a (left_mem_Icc.mpr le_rfl)) r (m (right_mem_Icc.mpr hle))
      unfold r at this; linarith
    · have := h l (m (left_mem_Icc.mpr hle)) D (b (left_mem_Icc.mpr le_rfl))
      unfold l at this; linarith
  have both (S : Set ℝ) (h : Bounded c S) (a : Icc 0 0 ⊆ S) (b : Icc D D ⊆ S) :
      D+w ≤ 2*c := by
    have := h 0 (a (left_mem_Icc.mpr le_rfl)) D (b (left_mem_Icc.mpr le_rfl))
    linarith
  rcases zero with a|b <;> rcases top with a'|b'
  · exact both A hA a a'
  · exact middle.elim (fun m => span A hA m (.inl a)) (fun m => span B hB m (.inr b'))
  · exact middle.elim (fun m => span A hA m (.inr a')) (fun m => span B hB m (.inl b))
  · exact both B hB b b'

theorem attain {D w c : ℝ} (h : D+w ≤ 2*c) : Possible D w c := by
  refine ⟨Icc 0 c, Icc (D-c) D, ?_, ?_, ?_⟩
  · intro x hx y hy
    linarith [hx.1,hy.2]
  · intro x hx y hy
    linarith [hx.1,hy.2]
  · intro x y hx _ hy hw
    by_cases he : y ≤ c
    · exact Or.inl (Icc_subset_Icc hx he)
    · exact Or.inr (Icc_subset_Icc (by linarith) hy)

theorem sharp {D w c : ℝ} (hw : 0 ≤ w) (hd : w ≤ D) :
    Possible D w c ↔ D+w ≤ 2*c := ⟨lower hw hd, attain⟩

/-- If the uncertainty width can be half the child diameter, the smallest
uniform child-to-parent ratio is 2/3. This contract is ours. -/
theorem two_thirds {r : ℝ} (hr : 0 ≤ r) (h1 : r ≤ 1) :
    Possible 1 (r/2) r ↔ 2/3 ≤ r := by
  rw [sharp (by linarith) (by linarith)]
  constructor <;> intro h <;> linarith

theorem room : Possible 1 (1/3) (2/3) := attain (by norm_num)

theorem no_room (w : ℝ) (hw : 0 < w) (hd : w ≤ 1) : ¬ Possible 1 w (1/2) := by
  rw [sharp hw.le hd]
  linarith

#print axioms lower
#print axioms attain
#print axioms sharp
#print axioms two_thirds
#print axioms room
#print axioms no_room
end TwoDoors
