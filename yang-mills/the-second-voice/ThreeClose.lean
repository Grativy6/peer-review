import WhatTransfers
import JointCovariance

open Filter YM.PhysicalTime YM.OperatorForm YM.RealTime YM.Ordered YM.Reflection YM.Joint
open scoped InnerProductSpace Topology
noncomputable section
namespace SecondVoice
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

open Set TopologicalSpace
theorem separable [CompleteSpace H] (x : ℕ → H) (Ω : H)
    (total : closure (↑(Submodule.span ℂ (range x)) : Set H) = ↑(ℂ ∙ Ω)ᗮ) :
    SeparableSpace H := by
  let U := Submodule.span ℂ (insert Ω (range x))
  have base : (ℂ ∙ Ω) ≤ U :=
    Submodule.span_mono (singleton_subset_iff.mpr (mem_insert _ _))
  have vis : (ℂ ∙ Ω)ᗮ ≤ U.topologicalClosure := by
    change (↑(ℂ ∙ Ω)ᗮ : Set H) ⊆ closure (↑U : Set H)
    rw [← total]
    exact closure_mono (Submodule.span_mono (subset_insert _ _))
  have cover : (univ : Set H) ⊆ closure (↑U : Set H) := by
    intro v _
    have p : (ℂ ∙ Ω).starProjection v ∈ (ℂ ∙ Ω) :=
      ((ℂ ∙ Ω).orthogonalProjectionOnto v).property
    have e := U.topologicalClosure.add_mem
      (vis (Submodule.sub_starProjection_mem_orthogonal (K:=ℂ ∙ Ω) v))
      (U.le_topologicalClosure (base p))
    rwa [sub_add_cancel] at e
  have u : TopologicalSpace.IsSeparable (↑U : Set H) :=
    ((countable_range x).insert Ω).isSeparable.span
  exact isSeparable_univ_iff.mp (u.closure.mono cover)

omit [InnerProductSpace ℂ H] in
theorem three_close [SeparableSpace H] (f : ℝ → H) {d : ℝ} (hd : 0 < d) :
    ∃ a b c : ℝ, a ≠ b ∧ b ≠ c ∧ c ≠ a ∧
      dist (f a) (f b) < d ∧ dist (f a) (f c) < d := by
  have small := half_pos hd
  let s := fun n => {r : ℝ | dist (f r) (denseSeq H n) < d/2}
  have large : ∃ n, ¬ (s n).Countable := by
    by_contra! all
    apply (not_countable_univ (α:=ℝ))
    apply (countable_iUnion all).mono
    intro x _
    obtain ⟨n,h⟩ := (denseRange_denseSeq H).exists_dist_lt (f x) small
    exact mem_iUnion.mpr ⟨n,h⟩
  obtain ⟨n,big⟩ := large
  have more (u : Set ℝ) (h : u.Countable) : ∃ a ∈ s n, a ∉ u := by
    by_contra! no;exact big (h.mono no)
  obtain ⟨a,ha,_⟩ := more ∅ countable_empty
  obtain ⟨b,hb,ne⟩ := more {a} (countable_singleton _)
  obtain ⟨c,hc,diff⟩ := more {a,b} ((countable_singleton _).insert _)
  simp only [mem_insert_iff,mem_singleton_iff,not_or] at diff
  have near (t : ℝ) (h : t ∈ s n) : dist (f a) (f t) < d := by
    have v := dist_triangle (f a) (denseSeq H n) (f t)
    rw [dist_comm (denseSeq H n) (f t)] at v
    simp only [s,mem_ofPred_eq] at ha h
    linarith only [v,ha,h]
  exact ⟨a,b,c,Ne.symm ne,Ne.symm diff.2,diff.1,near b hb,near c hc⟩

#print axioms separable
#print axioms three_close
end SecondVoice
