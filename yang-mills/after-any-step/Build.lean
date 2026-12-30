import LocalBudget
import Order
import Remove
/-! Remove one link at a time. The weighted projection must also remove
all previously eliminated coordinates, even for a non-product vacuum. -/
open MeasureTheory BothTurns Pool SiteFloor
open scoped Topology
noncomputable section
namespace AfterStep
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

def spread (w : X → ℝ) (f : C(X,ℝ)) :=
  ∫ x, w x * (f x - (∫ z, w z * f z ∂μ))^2 ∂μ

def quiet (j : E) (f : C(X,ℝ)) := ∀ h x, f (T j h*x) = f x

def readingSize (w : X → ℝ) (f : C(X,ℝ)) := ∫ x, w x * (f x)^2 ∂μ

def residualFree (w : X → ℝ) (F : C(X,ℝ)) (s : Finset E) (f : C(X,ℝ)) :=
  ∀ v : C(X,ℝ), (∀ k, k ∉ s → quiet T k v) →
    (∫ x, v x * (w x * F x) ∂μ) = ∫ x, v x * (w x * f x) ∂μ

def source (w : X → ℝ) (F : C(X,ℝ)) (j : E) (a : G × C(X,ℝ)) :=
  ∃ (s : Finset E) (f : C(X,ℝ)), j ∈ s ∧ (∀ k, k ∉ s → quiet T k f) ∧
    residualFree μ T w F s f ∧ ∀ x, a.2 x = f x - f (T j a.1*x)

omit [Fintype E] in
include ρ ct mulT one comm cw wp hr cmp bn ac an in
theorem remove_link (F : C(X,ℝ)) (s : Finset E) (j : E) (_hj : j ∉ s) (f : C(X,ℝ))
    (hf : ∀ k, k ∉ insert j s → quiet T k f) (proj : residualFree μ T w F (insert j s) f) :
    ∃ y : C(X,ℝ), ∃ a : G × C(X,ℝ), residualFree μ T w F s y ∧
      (∀ k, k ∉ s → quiet T k y) ∧ (a.1 ∈ A ∧ source μ T w F j a) ∧
      (∀ k, k ∉ insert j s → quiet T k a.2) ∧
      spread μ w f ≤ spread μ w y + R^2*(n:ℝ)^2 * readingSize μ w a.2 := by
  let U := {u : X | ∃ k, k ∉ s ∧ ∃ h, u = T k h}
  let y : C(X,ℝ) := ⟨shrink U w f,shrink_cont U cw wp f.continuous⟩
  obtain ⟨g,hg,bd⟩ := local_budget μ ρ (T j) (ct j) (mulT j) (one j) cw wp hr (cmp j) bn ac an f
  let r : C(X,ℝ) := ⟨fun x => f x - f (T j g*x),by fun_prop⟩
  refine ⟨y,(g,r),?_,?_,⟨hg,insert j s,f,by simp,hf,proj,fun _ => rfl⟩,?_,?_⟩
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
  have mean : (∫ x, w x * f x ∂μ) = ∫ x, w x * y x ∂μ := by
    simpa only [y,ContinuousMap.coe_mk,one_mul] using
      shrink_pair μ U cw wp f.continuous (continuous_const (y:=(1:ℝ))) (fun _ _ _ => rfl)
  unfold spread
  rw [mean,shrink_square μ U cw wp f.continuous (continuous_const
    (y:=(∫ x,w x*y x ∂μ))) (fun _ _ _ => rfl),add_comm]
  exact add_le_add le_rfl loss

include ρ ct mulT one comm cw wp hr cmp bn ac an in
theorem build :
    ∀ f : C(X,ℝ), ∃ y : C(X,ℝ), ∃ a : E → G × C(X,ℝ), (∀ k, quiet T k y) ∧
      (∀ j, (a j).1 ∈ A ∧ source μ T w f j (a j)) ∧
      (∀ j k, j ≠ k → quiet T j (a k).2 ∨ quiet T k (a j).2) ∧
      spread μ w f ≤ spread μ w y + R^2*(n:ℝ)^2 * ∑ j, readingSize μ w (a j).2 := by
  intro f
  obtain ⟨y,a,hy,ha,_,flow,le⟩ := assemble (quiet T)
    (fun j (a : G × C(X,ℝ)) => a.1 ∈ A ∧ source μ T w f j a) (fun k a => quiet T k a.2)
    (spread μ w) (fun _ a => readingSize μ w a.2) (R^2*(n:ℝ)^2)
    (residualFree μ T w f) (remove_link μ ρ T ct mulT one comm cw wp hr cmp bn ac an f)
    Finset.univ f (by simp) (fun _ _ => rfl)
  exact ⟨y,a,hy,fun j => ha j (Finset.mem_univ _),fun j k => flow j (Finset.mem_univ _)
    k (Finset.mem_univ _),le⟩

#print axioms remove_link
#print axioms build
end AfterStep
