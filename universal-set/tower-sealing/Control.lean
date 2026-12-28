import Names

/- Relabel the sole condition of a trivial forcing. The evaluated object
is unchanged. The raw rank budget of four can see only the first name. -/
namespace TowerReview
open ZFSet
abbrev Obj := ZFSet.{0}
def highLabel : Obj := {{{{∅}}}}

theorem rank_four : rank highLabel = 4 := by
  simp only [highLabel,rank_singleton,rank_empty,Order.succ_eq_add_one]
  norm_num

theorem short_code : rank ({pair ∅ ∅} : Obj) < 4 := by
  rw [pair,pair_eq_singleton,pair_eq_singleton]
  simp only [rank_singleton,rank_empty,Order.succ_eq_add_one]
  norm_num

theorem control :
    (∃ t : Obj, rank t < 4 ∧ val {∅} t = {∅}) ∧
    (∃ t : Obj, val {highLabel} t = {∅}) ∧
    (¬∃ t : Obj, rank t < 4 ∧ val {highLabel} t = {∅}) := by
  refine ⟨⟨_,short_code,val_one _ (Set.mem_singleton _)⟩,
    ⟨{pair ∅ highLabel},val_one _ (Set.mem_singleton _)⟩,?_⟩
  have high : ∀ q ∈ ({highLabel} : Set Obj), (4 : Ordinal) ≤ rank q := by
    intro q h
    rw [Set.mem_singleton_iff.mp h,rank_four]
  have tiny : rank ({∅} : Obj) < 4 := by
    rw [rank_singleton,rank_empty,Order.succ_eq_add_one]
    norm_num
  exact (cutoff_obstruction _ _ high (Set.mem_singleton _) tiny).2

end TowerReview
#print axioms TowerReview.control
