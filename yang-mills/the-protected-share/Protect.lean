import Charge
/-! Refine After Any Step by reserving the very first row before the induction. -/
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

include ρ ct mulT one comm cw wp hr cmp bn ac an in
theorem protect (f : C(X,ℝ)) (j : E) (g₀ : G) (good : g₀ ∈ A) :
    ∃ y : C(X,ℝ), ∃ a : E → G × C(X,ℝ), (∀ k, quiet T k y) ∧
      (∀ k, (a k).1 ∈ A ∧ source μ T w f k (a k)) ∧
      (∀ l k, l ≠ k → quiet T l (a k).2 ∨ quiet T k (a l).2) ∧
      spread μ w f ≤ spread μ w y + R^2*(n:ℝ)^2 * ∑ k, readingSize μ w (a k).2 ∧
      (∑ k, readingSize μ w (a k).2) ≤ 2*(1+R)*(spread μ w f - spread μ w y) ∧
      stepEnergy μ w f (T j g₀) ≤ readingSize μ w (a j).2 ∧ ∀ x, (a j).2 x = f x - f (T j (a j).1 * x) := by
  classical
  let s := Finset.univ.erase j
  have hj : j ∉ s := Finset.notMem_erase _ _
  let U := Set.range (T j)
  let z : C(X,ℝ) := ⟨shrink U w f,shrink_cont U cw wp f.continuous⟩
  obtain ⟨g₁,hg₁,bd₁⟩ := local_budget μ ρ (T j) (ct j) (mulT j) (one j) cw wp hr (cmp j) bn ac an f
  obtain ⟨g,hg,bd,pick⟩ : ∃ g ∈ A, (∫ x,w x*(f x - spin ρ (T j) f x)^2 ∂μ) ≤
      R^2*(n:ℝ)^2 * stepEnergy μ w f (T j g) ∧
      stepEnergy μ w f (T j g₀) ≤ stepEnergy μ w f (T j g) := by
    rcases le_total (stepEnergy μ w f (T j g₀)) (stepEnergy μ w f (T j g₁)) with a|a
    · exact ⟨g₁,hg₁,bd₁,a⟩
    exact ⟨g₀,good,bd₁.trans (mul_le_mul_of_nonneg_left a (by positivity)),le_rfl⟩
  let r : C(X,ℝ) := ⟨fun x => f x - f (T j g*x),by fun_prop⟩
  have hz : ∀ l, l ∉ s → quiet T l z := by
    intro l hl
    have e : l = j := by simpa [s] using hl
    subst l
    exact fun h x => shrink_fixed U w f _ ⟨h,rfl⟩ x
  have proj : residualFree μ T w f s z := by
    intro v hv
    apply shrink_pair μ U cw wp f.continuous v.continuous
    rintro _ ⟨h,rfl⟩
    exact hv j hj h
  have fixed : Fixed U (spin ρ (T j) f) := by
    rintro _ ⟨h,rfl⟩
    exact spin_fixed ρ _ (mulT j) f h
  have lift := shrink_square μ U cw wp f.continuous (spin_cont ρ _ (ct j) f.continuous) fixed
  have loss : (∫ x, w x*(f x-z x)^2 ∂μ) ≤ R^2*(n:ℝ)^2 * readingSize μ w r := by
    rw [lift] at bd
    exact (le_add_of_nonneg_right
      (integral_nonneg fun x => mul_nonneg (wp x).le (sq_nonneg _))).trans bd
  have mean : (∫ x, w x * f x ∂μ) = ∫ x, w x * z x ∂μ := by
    simpa only [z,ContinuousMap.coe_mk,one_mul] using
      shrink_pair μ U cw wp f.continuous (continuous_const (y:=(1:ℝ))) (fun _ _ _ => rfl)
  have debit : spread μ w f ≤ spread μ w z + R^2*(n:ℝ)^2 * readingSize μ w r := by
    unfold spread
    rw [mean,shrink_square μ U cw wp f.continuous (continuous_const
      (y:=(∫ x,w x*z x ∂μ))) (fun _ _ _ => rfl),add_comm]
    exact add_le_add le_rfl loss
  have bound : readingSize μ w r ≤ 2*(1+R)*(spread μ w f - spread μ w z) := by
    have inv : (T j g)⁻¹ = T j g⁻¹ := inv_eq_of_mul_eq_one_right (by rw [← mulT,mul_inv_cancel,one])
    have c := cap μ cw wp (T j g) (R:=R) (fun x => by rw [inv];exact cmp _ _ _) f z (hz j hj g)
    have eq : spread μ w f = (∫ x,w x*(f x-z x)^2 ∂μ) + spread μ w z := by
      unfold spread
      rw [mean,shrink_square μ U cw wp f.continuous (continuous_const
        (y:=(∫ x,w x*z x ∂μ))) (fun _ _ _ => rfl)]
      rfl
    rw [eq,add_sub_cancel_right]
    exact c
  obtain ⟨y,a,hy,ha,outside,pairs,le,lim⟩ := track (quiet T)
    (fun l (a : G × C(X,ℝ)) => a.1 ∈ A ∧ source μ T w f l a) (fun k a => quiet T k a.2)
    (spread μ w) (fun _ a => readingSize μ w a.2) (R^2*(n:ℝ)^2) (2*(1+R))
    (residualFree μ T w f) (charge μ ρ T ct mulT one comm cw wp hr cmp bn ac an f)
    s z hz proj
  let b := Function.update a j (g,r)
  have later {l : E} (ne : l ≠ j) : b l = a l := Function.update_of_ne ne _ _
  have mem {l : E} (ne : l ≠ j) : l ∈ s := by simp [s,ne]
  have init : b j = (g,r) := Function.update_self _ _ _
  have total : (∑ k, readingSize μ w (b k).2) =
        (∑ k ∈ s,readingSize μ w (a k).2) + readingSize μ w r := by
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ j),init]
    apply congrArg (· + readingSize μ w r)
    exact Finset.sum_congr rfl fun k hk => by rw [later (Finset.mem_erase.mp hk).1]
  refine ⟨y,b,hy,?_,?_,?_,?_,by rw [init];exact pick,by rw [init];intro u;rfl⟩
  · intro k
    by_cases same : k = j
    · subst k
      rw [init]
      exact ⟨hg,Finset.univ,f,Finset.mem_univ _,by simp,fun _ _ => rfl,fun _ => rfl⟩
    rw [later same]
    exact ha _ (mem same)
  · intro l k ne
    by_cases e : l=j
    · subst l
      rw [later ne.symm]
      exact Or.inl (outside _ (mem ne.symm) _ hj)
    rw [later e]
    by_cases q : k=j
    · subst k;exact Or.inr (outside _ (mem e) _ hj)
    rw [later q]
    exact pairs l (mem e) k (mem q) ne
  · rw [total]; linarith only [debit,le]
  · rw [total]; linarith only [bound,lim]

#print axioms protect
end Guard
