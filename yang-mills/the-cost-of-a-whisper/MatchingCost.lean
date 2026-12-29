import WitnessPrice
import MatrixSamples

/-!
The matching clause of the ordered transfer theorem. For one of its
witnesses a common positive price follows before asking for a gap.
No assumption on the rate of decay of the comparison spaces is used.
-/
open YM.Wilson YM.Reflection YM.Ordered YM.Mosco YM.TestWords
  YM.PhysicalTime YM.OperatorForm YM.LocalMatching Set Filter SchwartzMap
open scoped Topology InnerProductSpace
noncomputable section
namespace MatchingCost
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
local instance : InnerProductSpace ℝ E := InnerProductSpace.rclikeToReal ℂ E
local instance : FiniteDimensional ℝ E := Module.Finite.trans ℂ E (R := ℝ)
variable (j : E ≃ₗᵢ⋆[ℂ] E) (S : ComplexForms E)
    (unit : S 0 0 = 1) (rp : PolynomialPositive j S)
    (cov : ∀ n (f : Fin n → 𝓢(R4,E)) (t : ℝ), S n (fun i => timeAct t (f i)) = S n f)
    (cluster : ∀ n m (f : Fin n → 𝓢(R4,E)) (g : Fin m → 𝓢(R4,E)),
      BoundedTuple f → BoundedTuple g →
      Tendsto (fun t : ℝ => S (n+m) (Fin.append f (fun i => timeAct t (g i)))) atTop
        (𝓝 (S n f * S m g)))
variable {V : ℕ → Type*} [∀ i, NormedAddCommGroup (V i)] [∀ i, InnerProductSpace ℂ (V i)]
    (T : ∀ i, V i →L[ℂ] V i) (a : ℕ → ℝ)
    (ha : ∀ i, 0 < a i) (az : Tendsto a atTop (𝓝 0))
    (sym : ∀ i u w, inner ℂ (T i u) w = inner ℂ u (T i w))
    (con : ∀ i w, ‖T i w‖ ≤ ‖w‖)
    (A : Set (testSpan E)) (z : testSpan E → ∀ i, V i)
    (live : ∃ x ∈ A, ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ i in atTop, δ ≤ ‖z x i‖^2)

include cov cluster ha az sym con live
set_option maxHeartbeats 3200000 in
theorem compulsory (observed : ∀ x ∈ A, ∀ k : ℕ, Tendsto (gridPair T a (z x) k) atTop
        (𝓝 ((momentQuotient j S unit rp).connectedValue timeSpan compactOne x k))) :
    ∃ x ∈ A, ∃ c : ℝ, 0 < c ∧ ∀ᶠ i in atTop, c ≤ ‖T i (z x i)‖ := by
  let p := momentQuotient j S unit rp
  obtain ⟨H,sa,nn,_,ker,act⟩ := momentQuotient_generator j S unit rp cov cluster
  obtain ⟨x,hx,δ,hd,ex⟩ := live
  have at0 : 0 < p.connectedValue timeSpan compactOne x 0 := by
    simpa using WitnessPrice.zero_signal T (z x) a hd ex (observed x hx 0)
  have at1 := FirstPositive.connected p timeSpan compactOne H sa nn
    (momentQuotient_unit j S unit rp) ker act x at0 1 (by norm_num)
  have first : Tendsto (gridPair T a (z x) 1) atTop
      (𝓝 (p.connectedValue timeSpan compactOne x 1)) := by simpa using observed x hx 1
  refine ⟨x,hx,Real.sqrt (p.connectedValue timeSpan compactOne x 1 / 2),
    Real.sqrt_pos.mpr (half_pos at1),?_⟩
  exact WitnessPrice.price T (z x) a ha az sym con at1 first _
    (Eventually.of_forall (fun _ => le_rfl))

open ProbeClock
set_option maxHeartbeats 3200000 in
theorem finite_matrix (P : ∀ i, V i →L[ℂ] V i) (m : ℝ)
    (ok : ∀ᶠ i in atTop, Agreement (T i) (P i) (a i) m)
    (observed : ∀ x ∈ A, ∀ k : ℕ, Tendsto (reading T P a (z x) k) atTop
        (𝓝 ((momentQuotient j S unit rp).connectedValue timeSpan compactOne x k))) :
    ∃ x ∈ A, ∃ c : ℝ, 0 < c ∧ ∀ᶠ i in atTop, c ≤ ‖T i (z x i)‖ := by
  apply compulsory j S unit rp cov cluster T a ha az sym con A z live
  intro x hx
  exact (comparison T P a (z x) az m ok
    (fun k : ℕ => (momentQuotient j S unit rp).connectedValue timeSpan compactOne x k)).mp
      (observed x hx)

#print axioms compulsory
#print axioms finite_matrix
end MatchingCost

