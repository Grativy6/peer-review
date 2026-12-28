import Recovery
import Mathlib.SetTheory.Cardinal.Arithmetic

/- Two different stages. The size argument is in the ground universe.
The final contradiction uses a specified family of ground subsets, and
does not assume cardinals remain unchanged in a forcing extension. -/
namespace TowerReview
open Cardinal
universe u
variable {ι T : Type u}

/-- Pick a subset outside the union of all the small families. -/
theorem escape [Nonempty T] (large : ℵ₀ ≤ #ι) (few : #T ≤ #ι)
    (F : T → Set (Set ι)) :
    ∃ a : Set ι, ∀ t, a ∈ F t → #ι < #(F t) := by
  classical
  let small (t : T) : Set (Set ι) := if #(F t) ≤ #ι then F t else ∅
  have bound (t : T) : #(small t) ≤ #ι := by
    by_cases e : #(F t) ≤ #ι
    · simp [small,e]
    · simp [small,e]
  have upper : #(⋃ t, small t) ≤ #ι := by
    calc
      _ ≤ #T * ⨆ t, #(small t) := mk_iUnion_le _
      _ ≤ #ι * #ι := mul_le_mul few (ciSup_le bound) zero_le zero_le
      _ = #ι := mul_eq_self large
  by_contra bad
  have all : (⋃ t, small t) = Set.univ := by
    apply Set.eq_univ_of_forall
    intro a
    by_contra ha
    apply bad
    refine ⟨a,fun t hit => lt_of_not_ge ?_⟩
    intro le
    apply ha
    exact Set.mem_iUnion.mpr ⟨t,by simpa only [small,ite_eq_left le] using hit⟩
  rw [all,mk_univ,mk_set] at upper
  exact (not_le.mpr (Cardinal.cantor _)) upper

variable [LinearOrder ι]

def First (a b : Set ι) (i : ι) : Prop :=
  ¬ (i ∈ a ↔ i ∈ b) ∧ ∀ j < i, (j ∈ a ↔ j ∈ b)

def spread (F : Set (Set ι)) : Set ι :=
  {i | ∃ a ∈ F, ∃ b ∈ F, First a b i}

theorem first_exists [WellFoundedLT ι] (a b : Set ι) (e : a ≠ b) :
    ∃ i, First a b i := by
  classical
  let D := {i | ¬ (i ∈ a ↔ i ∈ b)}
  have ne : D.Nonempty := by
    by_contra empty
    exact e (Set.ext fun i => by_contra fun no => empty ⟨i,no⟩)
  obtain ⟨i,hi,least⟩ := wellFounded_lt.has_min D ne
  exact ⟨i,hi,fun j lt => by_contra fun no => least j no lt⟩

/-- A small initial segment cannot distinguish all members of a large family. -/
theorem spread_unbounded [WellFoundedLT ι] (thin : ∀ j : ι, #(Set (Set.Iio j)) ≤ #ι)
    (F : Set (Set ι)) (big : #ι < #F) (j : ι) :
    ∃ i ∈ spread F, j ≤ i := by
  classical
  by_contra bound
  let truncate (a : ↥F) := {i : ↥(Set.Iio j) | i.val ∈ a.val}
  have inj : Function.Injective truncate := by
    intro a b same
    apply Subtype.ext
    by_contra ne
    obtain ⟨i,h⟩ := first_exists _ _ ne
    have mem : i ∈ spread F := ⟨a,a.property,b,b.property,h⟩
    have lt : i < j := lt_of_not_ge (fun ge => bound ⟨i,mem,ge⟩)
    exact h.1 ((Set.ext_iff.mp same) ⟨i,lt⟩)
  exact (not_le.mpr big) ((mk_le_of_injective inj).trans (thin j))

/-- Only the ground model needs the cardinal hypotheses. -/
theorem ground_choice [Nonempty T] [WellFoundedLT ι] (large : ℵ₀ ≤ #ι) (few : #T ≤ #ι)
    (thin : ∀ j : ι, #(Set (Set.Iio j)) ≤ #ι) (F : T → Set (Set ι)) :
    ∃ a : Set ι, ∀ t, a ∈ F t → ∀ j, ∃ i ∈ spread (F t), j ≤ i := by
  obtain ⟨a,h⟩ := escape large few F
  exact ⟨a,fun t hit => spread_unbounded thin _ (h t hit)⟩

end TowerReview
#print axioms TowerReview.escape
#print axioms TowerReview.first_exists
#print axioms TowerReview.spread_unbounded
#print axioms TowerReview.ground_choice
