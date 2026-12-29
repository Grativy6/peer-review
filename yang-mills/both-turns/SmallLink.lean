import ChosenTurn
import OneLinkMove
import SpinInverse130
open Filter MeasureTheory YM.Wilson
open scoped Topology ComplexOrder
noncomputable section
namespace BothTurns
variable {G V : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
    (π : G →* (V ≃ₗᵢ[ℂ] V)) (hπ : ∀ v, Continuous (fun g => π g v))

omit [IsTopologicalGroup G] in
include hπ in
theorem sizes {b : ℝ} (hb : 0 < b) : ∀ᶠ g in 𝓝 (1 : G), Size π g b := by
  let R := fun g => (π g).toContinuousLinearEquiv.toContinuousLinearMap
  have c : Continuous R := continuous_clm_apply.mpr hπ
  have h : ‖R 1 - (1 : V →L[ℂ] V)‖ < b := by
    have one : R 1 = 1 := by ext z; simp [R]
    rwa [one,sub_self,norm_zero]
  filter_upwards [((c.sub continuous_const).norm.tendsto 1).eventually (gt_mem_nhds h)] with g hg
  intro z
  exact ((R g-1).le_opNorm z).trans (mul_le_mul_of_nonneg_right hg.le (norm_nonneg _))

variable [ConnectedSpace G] {I : Type*} [Fintype I] [DecidableEq I]

include hπ in
theorem obtain_link {Y : Type*} (F : (I → G) → Y) (nc : ∃ x y, F x ≠ F y)
    {b : ℝ} (hb : 0 < b) :
    ∃ (i : I) (g : G) (r : I → ℝ),
      let h := Function.update (1 : I → G) i g
      Allows π h r ∧ energy r = b^2 ∧ ∃ x, F (h*x) ≠ F x := by
  obtain ⟨i,z,diff⟩ := exists_nonconstant_link_slice F nc
  obtain ⟨g,gs,a,ha⟩ := exists_small_move (fun v => F (Function.update z i v)) diff
    (show {g | Size π g b} ∈ 𝓝 (1:G) from sizes π hπ hb)
  let r := fun j => if j=i then b else 0
  refine ⟨i,g,r,?_⟩
  intro h
  refine ⟨?_,?_,?_⟩
  · intro j
    by_cases eq : j=i
    · subst j
      simp only [h,r,Function.update_self,ite_true]
      exact ⟨hb.le,gs⟩
    · simp [h,r,eq,Size]
  · unfold energy
    rw [Finset.sum_eq_single i]
    · simp [r]
    · intro j _ ne; simp [r,ne]
    · simp
  · let x := Function.update z i a
    have tr : h*x = Function.update z i (g*a) := by
      funext j
      by_cases eq : j=i
      · subst j; simp [h,x]
      · simp [h,x,eq]
    exact ⟨x,by rw [tr];exact ha.symm⟩

section Mean
variable {X : Type*} [Group X] [TopologicalSpace X] [IsTopologicalGroup X]
    [CompactSpace X] [MeasurableSpace X] [BorelSpace X] (ν : Measure X)
    [IsProbabilityMeasure ν] [ν.IsOpenPosMeasure]
theorem positive (Ω F : C(X,ℂ)) (op : ∀ x, 0 < Ω x)
    {h : X} (diff : ∃ x, F (h*x) ≠ F x) : 0 < mean ν Ω F h := by
  obtain ⟨x,ne⟩ := diff
  have c : Continuous (fun x => delta F h x * weight Ω x) := (dc F h).mul (wc Ω)
  exact integral_pos_of_integrable_nonneg_ne_zero c (int ν c)
    (fun y => mul_nonneg (norm_nonneg _) (wpos Ω y (op y)).le)
    (mul_pos (norm_pos_iff.mpr (sub_ne_zero.mpr ne)) (wpos Ω x (op x))).ne'
end Mean
#print axioms sizes
#print axioms obtain_link
#print axioms positive
end BothTurns
