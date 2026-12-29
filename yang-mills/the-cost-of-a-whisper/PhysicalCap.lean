import NoFlash
/-!
One common strict contraction at physical time one on a form-dense set.
The density here concerns the set itself, not just its linear span.
We use the release's sampled_physical_edge for its spectral conclusion.
-/
open Filter Set YM.PhysicalTime YM.Wilson YM.OperatorForm YM.Mosco
open scoped Topology InnerProductSpace
noncomputable section
namespace PhysicalCap

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    {S : ℝ → V →L[ℂ] V}

theorem half (p : ShortTime.Law S) (x : V) (t : ℝ) (ht : 0 ≤ t) :
    (inner ℂ x (S t x)).re = ‖S (t/2) x‖^2 := by
  have h : 0 ≤ t/2 := by positivity
  have w := p.flow.add_apply _ h _ h x
  rw [add_halves] at w
  rw [w,← p.sym _ h,norm_sq_eq_re_inner (𝕜:=ℂ)]
  rfl

theorem iterate (p : ShortTime.Law S) (C : Set V) (m : ℝ)
    (preserved : ∀ x ∈ C, ∀ t, 0 ≤ t → S t x ∈ C)
    (bound : ∀ x ∈ C, ‖S (1/2) x‖^2 ≤ ‖x‖^2 * Real.exp (-m)) (v : V) (hv : v ∈ C)
    (n : ℕ) : (inner ℂ v (S n v)).re ≤ ‖v‖^2 * Real.exp (-m * n) := by
  rw [half p _ _ (Nat.cast_nonneg _)]
  induction n with
  | zero => simp [p.flow.zero_apply]
  | succ n ih =>
    have hn : 0 ≤ (n:ℝ)/2 := by positivity
    have b := bound _ (preserved v hv _ hn)
    rw [Nat.cast_succ,show ((n:ℝ)+1)/2 = 1/2 + n/2 by ring,
      p.flow.add_apply _ (by norm_num) _ hn,mul_add,mul_one,Real.exp_add,← mul_assoc]
    exact b.trans (mul_le_mul_of_nonneg_right ih (Real.exp_pos _).le)

variable {X : Type*} [AddCommGroup X] [Module ℂ X]
    (p : PositiveForm X) (L : ℝ → X →ₗ[ℂ] X) (o : X)
    (D : p.Space →ₗ.[ℂ] p.Space) (sa : IsSelfAdjoint D)
    (nn : ∀ u : D.domain, 0 ≤ (inner ℂ u.val (D u)).re)
    (unit : p.q o o = 1) (ker : D.ker = ℂ ∙ p.insert o)
    (act : ∀ t, 0 ≤ t → ∀ y, heatFlow D sa nn t (p.insert y) = p.insert (L t y))
include unit ker act

theorem centering (x : X) (t : ℝ) (ht : 0 ≤ t) :
    let v := p.insert x - kernelProjection D sa (p.insert x)
    p.connectedValue L o x t = (inner ℂ v (heatFlow D sa nn t v)).re := by
  intro v
  have rank := YM.Doob.rank_one_projection (p.insert o) (p.insert_unit o unit) D sa ker
  obtain ⟨law,gen⟩ := heat_laws D sa nn
  unfold v
  rw [← centered_time_matrix law D sa gen (p.insert o) rank _ _ _ ht,act _ ht]
  simp only [p.inner_insert,PositiveForm.connectedValue]

set_option maxHeartbeats 2400000 in
theorem one (A : Set X) (dense : p.FormDense A) (m : ℝ) (hm : 0 < m)
    (tested : ∀ x ∈ A, p.connectedValue L o x 1 ≤ p.connectedValue L o x 0 * Real.exp (-m))
    (live : ∃ x : X, 0 < p.connectedValue L o x 0) :
    ContinuumSpectralConclusion D sa (heatFlow D sa nn) (p.insert o) m := by
  let c := fun x => p.insert x - kernelProjection D sa (p.insert x)
  let S := heatFlow D sa nn
  have law := ShortTime.heat_law D sa nn
  have val := centering p L o D sa nn unit ker act
  have cl : closure (c '' A) = (↑D.kerᗮ : Set p.Space) := by
    have rank := YM.Doob.rank_one_projection (p.insert o) (p.insert_unit o unit) D sa ker
    simp only [c,rank,InnerProductSpace.rankOne_apply,ker]
    exact dense_centered_image (p.insert o) (p.insert_unit o unit) p.insert A
      ((p.formDense_iff A).mp dense)
  have zero (x : X) : p.connectedValue L o x 0 = ‖c x‖^2 := by
    rw [val _ _ le_rfl,law.flow.zero_apply]
    exact (norm_sq_eq_re_inner (𝕜:=ℂ) (c x)).symm
  let B : Set p.Space := {v | ‖S (1/2) v‖^2 ≤ ‖v‖^2 * Real.exp (-m)}
  have closed : IsClosed B := by
    apply isClosed_le
    · exact ((S (1/2)).continuous.norm.pow 2)
    · exact (continuous_id.norm.pow 2).mul continuous_const
  have bound : (↑D.kerᗮ : Set p.Space) ⊆ B := by
    rw [← cl]
    apply closure_minimal _ closed
    rintro _ ⟨x,hx,rfl⟩
    have b := tested x hx
    rw [zero,val _ 1 zero_le_one,half law _ _ zero_le_one] at b
    exact b
  obtain ⟨sg,gen⟩ := heat_laws D sa nn
  refine p.sampled_physical_edge (fun _ => p) (fun _ _ => tendsto_const_nhds)
    L o D sa nn unit ker act dense (fun k => (k:ℝ)) (fun _ => Nat.cast_nonneg _)
    tendsto_natCast_atTop_atTop m hm ?_ ?_
  · intro x _
    refine ⟨‖c x‖^2,sq_nonneg _,fun k => Eventually.of_forall fun _ => ?_⟩
    rw [val _ _ (Nat.cast_nonneg _)]
    exact iterate law (↑D.kerᗮ) m
      (fun _ hv => orbit_mem_complement sg D sa gen hv) (fun _ hv => bound hv)
      (c x) (sub_kernelProjection_mem_orthogonal D sa _) k
  · obtain ⟨x,hx⟩ := live
    exact ⟨x,_,hx,Eventually.of_forall fun _ => le_rfl⟩

#print axioms half
#print axioms iterate
#print axioms centering
#print axioms one
end PhysicalCap

