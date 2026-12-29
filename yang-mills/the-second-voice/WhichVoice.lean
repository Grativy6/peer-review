import Pencil
open scoped InnerProductSpace
noncomputable section
namespace SecondVoice
variable {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    (A : V →ₗ[ℂ] W) (t : ℝ)

theorem quiet (x : V) (bad : ¬ wins A t x) (a : ℂ) :
    a • x ≠ 0 → 0 < ‖a‖^2 * deficit A t x := by
  intro ne
  have na : a ≠ 0 := fun e => ne (by rw [e,zero_smul])
  have nx : x ≠ 0 := fun e => ne (by rw [e,smul_zero])
  exact mul_pos (sq_pos_of_pos (norm_pos_iff.mpr na))
    (lt_of_not_ge fun h => bad ⟨nx,h⟩)

theorem nonnegative (x : V) (bad : ¬ wins A t x) : 0 ≤ deficit A t x := by
  by_cases z : x = 0
  · simp [z,deficit]
  exact (lt_of_not_ge fun h => bad ⟨z,h⟩).le

theorem no_mix (x y : V) (h : cross A t x y = 0)
    (nx : ¬ wins A t x) (ny : ¬ wins A t y) (a b : ℂ) :
    ¬ wins A t (a • x+b • y) := by
  rintro ⟨ne,le⟩
  rw [independent_cost A t x y h] at le
  by_cases z : a • x = 0
  · rw [z,zero_add] at ne
    exact (add_pos_of_nonneg_of_pos
      (mul_nonneg (sq_nonneg _) (nonnegative A t _ nx)) (quiet A t _ ny _ ne)).not_ge le
  exact (add_pos_of_pos_of_nonneg (quiet A t _ nx _ z)
    (mul_nonneg (sq_nonneg _) (nonnegative A t _ ny))).not_ge le

theorem decision (x y : V) :
    mobile A t x y ↔ wins A t x ∨ wins A t y ∨
      (0 < deficit A t x ∧ pivot A t x y ≠ 0 ∧ disc A t x y ≤ 0) := by
  constructor
  · rintro ⟨z,mem,hz⟩
    obtain ⟨a,b,rfl⟩ := Submodule.mem_span_pair.mp mem
    by_cases nx : wins A t x
    · exact .inl nx
    by_cases ny : wins A t y
    · exact .inr (.inl ny)
    have xe : x ≠ 0 := by
      intro eq
      subst x
      rw [smul_zero,zero_add] at hz
      have k := quiet A t y ny b hz.1
      rw [← scale_cost] at k
      exact k.not_ge hz.2
    have hd : 0 < deficit A t x := lt_of_not_ge fun h => nx ⟨xe,h⟩
    have hp : wins A t (pivot A t x y) := by
      by_contra no
      let p := (deficit A t x:ℂ)
      have np : p ≠ 0 := Complex.ofReal_ne_zero.mpr hd.ne'
      have good : wins A t (p • (a • x+b • y)) :=
        ⟨smul_ne_zero np hz.1,by rw [scale_cost]; exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) hz.2⟩
      have eq : p • (a • x+b • y) =
          (p*a+b*cross A t x y) • x + b • pivot A t x y := by
        rw [pivot,smul_add,smul_sub,add_smul,smul_smul,smul_smul,smul_smul,smul_smul,
          mul_comm b p]
        abel
      rw [eq] at good
      exact no_mix A t _ _ (cancelled A t x y) nx no _ _ good
    have p := hp.2
    rw [pivot_value] at p
    exact .inr (.inr ⟨hd,hp.1,nonpos_of_mul_nonpos_right p hd⟩)
  rintro (h|h|⟨p,nz,sgn⟩)
  · exact ⟨x,Submodule.subset_span (by simp),h⟩
  · exact ⟨y,Submodule.subset_span (by simp),h⟩
  refine ⟨pivot A t x y,?_,nz,?_⟩
  · exact Submodule.sub_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
  rw [pivot_value]
  exact mul_nonpos_of_nonneg_of_nonpos p.le sgn

theorem strict_witness (x y : V) (p : 0 < deficit A t x) (h : disc A t x y < 0) :
    t*‖pivot A t x y‖^2 < ‖A (pivot A t x y)‖^2 :=
  sub_neg.mp ((pivot_value A t x y).trans_lt (mul_neg_of_pos_of_neg p h))

#print axioms quiet
#print axioms nonnegative
#print axioms no_mix
#print axioms decision
#print axioms strict_witness
end SecondVoice
