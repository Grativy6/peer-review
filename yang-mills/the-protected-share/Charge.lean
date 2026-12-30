import Cap
import Track
/-! Add the other side to the row estimate from After Any Step.
The same order of projections must give both bounds. -/
open AfterStep
open MeasureTheory BothTurns Pool SiteFloor
open scoped Topology
noncomputable section
namespace Guard
set_option maxHeartbeats 1800000
variable {X G : Type*} [Group X] [TopologicalSpace X] [IsTopologicalGroup X]
    [CompactSpace X] [T2Space X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    (μ : Measure X) [μ.IsHaarMeasure] [IsProbabilityMeasure μ]
    (ρ : Measure G) [IsProbabilityMeasure ρ] [ρ.IsMulLeftInvariant]
variable {E : Type*} [Fintype E] [DecidableEq E]
    (T : E → G → X) (ct : ∀ j, Continuous (T j))
    (mulT : ∀ j g h, T j (g*h) = T j g*T j h)
    (one : ∀ j, T j 1 = 1)
    (comm : ∀ j k, j ≠ k → ∀ g h, T j g * T k h = T k h * T j g)
    {w : X → ℝ} (cw : Continuous w) (wp : ∀ x, 0 < w x)
    {R : ℝ} (hr : 0 < R) (cmp : ∀ j g x, w (T j g*x) ≤ R*w x)
    {A : Set G} {n : ℕ} (bn : Budget A n) (ac : IsCompact A) (an : A.Nonempty)

omit [Fintype E] in
include ρ ct mulT one comm cw wp hr cmp bn ac an in
theorem charge (F : C(X,ℝ)) (s : Finset E) (j : E) (_hj : j ∉ s) (f : C(X,ℝ))
    (hf : ∀ k, k ∉ insert j s → quiet T k f) (proj : residualFree μ T w F (insert j s) f) :
    ∃ y : C(X,ℝ), ∃ a : G × C(X,ℝ), residualFree μ T w F s y ∧
      (∀ k, k ∉ s → quiet T k y) ∧ (a.1 ∈ A ∧ source μ T w F j a) ∧
      (∀ k, k ∉ insert j s → quiet T k a.2) ∧
      spread μ w f ≤ spread μ w y + R^2*(n:ℝ)^2 * readingSize μ w a.2 ∧
      readingSize μ w a.2 ≤ 2*(1+R)*(spread μ w f-spread μ w y) := by
  let U : Set X := {u : X | ∃ k, k ∉ s ∧ ∃ h, u = T k h}
  let y : C(X,ℝ) := ⟨shrink U w f,shrink_cont U cw wp f.continuous⟩
  obtain ⟨g,hg,bd⟩ := local_budget μ ρ (T j) (ct j) (mulT j) (one j) cw wp hr (cmp j) bn ac an f
  let r : C(X,ℝ) := ⟨fun x => f x - f (T j g*x),by fun_prop⟩
  have eq : spread μ w f = spread μ w y + ∫ x,w x*(f x-y x)^2 ∂μ := by
    have e : (∫ x,w x*f x ∂μ) = ∫ x,w x*y x ∂μ := by
      simpa only [y,ContinuousMap.coe_mk,one_mul] using
        shrink_pair μ U cw wp f.continuous (continuous_const (y:=(1:ℝ))) (fun _ _ _ => rfl)
    unfold spread
    rw [e,shrink_square μ U cw wp f.continuous (continuous_const
      (y:=(∫ x,w x*y x ∂μ))) (fun _ _ _ => rfl),add_comm]
    rfl
  have caprow : readingSize μ w r ≤ 2*(1+R)*(spread μ w f-spread μ w y) := by
    have inv : (T j g)⁻¹ = T j g⁻¹ := inv_eq_of_mul_eq_one_right (by rw [← mulT,mul_inv_cancel,one])
    rw [eq,add_sub_cancel_left]
    exact cap μ cw wp _ (R:=R) (fun x => by rw [inv];exact cmp _ _ _) f y
      (shrink_fixed U w f (T j g) ⟨j,_hj,g,rfl⟩)
  refine ⟨y,(g,r),?_,?_,⟨hg,insert j s,f,by simp,hf,proj,fun _ => rfl⟩,?_,?_,caprow⟩
  · intro v hv
    apply (proj v fun k hk => hv k (fun h => hk (Finset.mem_insert.mpr (Or.inr h)))).trans
    apply shrink_pair μ U cw wp f.continuous v.continuous
    rintro _ ⟨k,hk,g',rfl⟩
    exact hv k hk g'
  · intro k hk h x
    exact shrink_fixed U w f _ ⟨k,hk,h,rfl⟩ x
  · intro k hk h x
    have ne : j ≠ k := by intro t; apply hk; simp [t]
    change f (T k h*x) - f (T j g*(T k h*x)) = f x - f (T j g*x)
    rw [hf k hk h,← mul_assoc,comm j k ne g h,mul_assoc,hf k hk h]
  have fixed : Fixed U (spin ρ (T j) f) := by
    rintro _ ⟨k,hk,h,rfl⟩ x
    by_cases same : k=j
    · subst k; exact spin_fixed ρ _ (mulT j) f h x
    exact spin_commute ρ (T j) f (T k h) (comm k j same h)
      (hf k (by simp [same,hk]) h) x
  have lift := shrink_square μ U cw wp f.continuous (spin_cont ρ _ (ct j) f.continuous) fixed
  have loss : (∫ x, w x*(f x-y x)^2 ∂μ) ≤ R^2*(n:ℝ)^2 * readingSize μ w r := by
    rw [lift] at bd
    exact (le_add_of_nonneg_right
      (integral_nonneg fun x => mul_nonneg (wp x).le (sq_nonneg _))).trans bd
  rw [eq]
  exact add_le_add le_rfl loss

#print axioms charge
end Guard
