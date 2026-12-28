import Mathlib.SetTheory.ZFC.Rank
import Mathlib.Tactic

/- Review 17. The distinction between name rank and value rank.
   Kuratowski pairs, with the name first. No model of forcing is assumed. -/
namespace TowerReview
open ZFSet
universe u

variable {x p t : ZFSet.{u}}

theorem belowPair (h : pair x p ∈ t) : rank x < rank t ∧ rank p < rank t := by
  have e : ({x,p} : ZFSet) ∈ pair x p := by simp [pair]
  have b := lt_trans (rank_lt_of_mem e) (rank_lt_of_mem h)
  exact ⟨lt_trans (rank_lt_of_mem (by simp)) b,lt_trans (rank_lt_of_mem (by simp)) b⟩

def active (H : Set ZFSet.{u}) (t : ZFSet.{u}) : ZFSet.{u} :=
  (⋃₀ (⋃₀ t)).sep fun s => ∃ p ∈ H, pair s p ∈ t

theorem active_iff (H : Set ZFSet.{u}) :
    x ∈ active H t ↔ ∃ p ∈ H, pair x p ∈ t := by
  rw [active, mem_sep]
  refine ⟨And.right, fun e => ⟨?_,e⟩⟩
  obtain ⟨p,_,hp⟩ := e
  exact mem_sUnion.mpr ⟨{x,p},mem_sUnion.mpr ⟨pair x p,hp,by simp [pair]⟩,by simp⟩

theorem active_lt (H : Set ZFSet.{u}) (s : ↥(active H t)) : rank s.val < rank t := by
  obtain ⟨_,_,hp⟩ := (active_iff H).mp s.property
  exact (belowPair hp).1

/-- A total recursive valuation. Extraneous non-pair entries are ignored. -/
noncomputable def val (H : Set ZFSet.{u}) (t : ZFSet.{u}) : ZFSet.{u} :=
  ZFSet.range (fun s : ↥(active H t) => val H s.val)
termination_by rank t
decreasing_by exact active_lt H _

theorem mem_val (H : Set ZFSet.{u}) :
    x ∈ val H t ↔ ∃ s p, p ∈ H ∧ pair s p ∈ t ∧ val H s = x := by
  rw [val,mem_range]
  constructor
  · rintro ⟨s,h⟩
    obtain ⟨p,hp,e⟩ := (active_iff H).mp s.property
    exact ⟨s.val,p,hp,e,h⟩
  · rintro ⟨s,p,hp,e,h⟩
    exact ⟨⟨s,(active_iff H).mpr ⟨p,hp,e⟩⟩,h⟩

theorem val_empty (H : Set ZFSet.{u}) : val H ∅ = ∅ := by
  apply ZFSet.ext
  intro x
  simp [mem_val]

theorem val_one (H : Set ZFSet.{u}) (hp : p ∈ H) :
    val H {pair ∅ p} = {∅} := by
  apply ZFSet.ext
  intro x
  rw [mem_val,mem_singleton]
  constructor
  · rintro ⟨s,q,_,e,h⟩
    have eq := (pair_inj.mp (mem_singleton.mp e)).1
    rw [← h,eq,val_empty]
  · rintro rfl
    exact ⟨∅,p,hp,by simp,val_empty _⟩

/-- If the conditions are all too high, low raw names evaluate to zero. -/
theorem high_conditions (H : Set ZFSet.{u}) (a : Ordinal.{u})
    (high : ∀ q ∈ H, a ≤ rank q) (low : rank t < a) : val H t = ∅ := by
  apply ZFSet.ext
  intro x
  rw [mem_val]
  constructor
  · rintro ⟨s,q,hq,h,_⟩
    exact (not_lt.mpr (high q hq) (lt_trans (belowPair h).2 low)).elim
  · simp

/-- This holds even if H is generic. The value is genuinely low. -/
theorem cutoff_obstruction (H : Set ZFSet.{u}) (a : Ordinal.{u})
    (high : ∀ q ∈ H, a ≤ rank q) (hp : p ∈ H)
    (tiny : rank ({∅} : ZFSet.{u}) < a) :
    (∃ t, val H t = ({∅} : ZFSet.{u}) ∧ rank (val H t) < a) ∧
    ¬ ∃ t, rank t < a ∧ val H t = ({∅} : ZFSet.{u}) := by
  refine ⟨⟨{pair ∅ p},val_one H hp,by rwa [val_one H hp]⟩,?_⟩
  rintro ⟨s,hs,h⟩
  rw [high_conditions H a high hs] at h
  have bad : (∅ : ZFSet.{u}) ∈ ∅ := h.symm ▸ (mem_singleton.mpr rfl : (∅ : ZFSet.{u}) ∈ {∅})
  exact notMem_empty _ bad

/-- Raw names cannot give values of higher rank. -/
theorem rank_value (H : Set ZFSet.{u}) (t : ZFSet.{u}) : rank (val H t) ≤ rank t := by
  rw [rank_le_iff]
  intro x hx
  obtain ⟨s,p,_,e,rfl⟩ := (mem_val H).mp hx
  exact lt_of_le_of_lt (rank_value H s) (belowPair e).1
termination_by rank t
decreasing_by exact (belowPair e).1

end TowerReview
#print axioms TowerReview.mem_val
#print axioms TowerReview.high_conditions
#print axioms TowerReview.cutoff_obstruction
#print axioms TowerReview.rank_value
