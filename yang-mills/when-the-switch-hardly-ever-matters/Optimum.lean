import SpatialFloor

/-! With a positive quadratic price, this orbit-invariant real test pays
exactly the projected energy. No pointwise unit bound is imposed here. -/
open MeasureTheory BothTurns Pool
noncomputable section
namespace RareResponse
set_option maxHeartbeats 1200000
variable {X : Type*} [Group X] [TopologicalSpace X] [IsTopologicalGroup X]
    [CompactSpace X] [T2Space X] [SecondCountableTopology X]
    [MeasurableSpace X] [BorelSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]
    (s : Set X) {q g : X → ℝ}

theorem attain (cq : Continuous q) (pos : ∀ x, 0 < q x) (cg : Continuous g) :
    ∃ f : X → ℝ, Continuous f ∧ Fixed s f ∧
      (∫ x, (avg s g x)^2 / avg s q x ∂μ) =
        2 * (∫ x, f x * g x ∂μ) - (∫ x, q x * (f x)^2 ∂μ) := by
  let f := fun x => avg s g x / avg s q x
  have pq := avg_pos s cq pos
  have cf : Continuous f := (smooth s cg).div (smooth s cq) (fun x => (pq x).ne')
  have ok : Fixed s f := by
    intro k hk x
    unfold f
    rw [stable s g k hk x, stable s q k hk x]
  have ok₂ : Fixed s (fun x => (f x)^2) := by
    intro k hk x
    exact congrArg (fun y : ℝ => y^2) (ok k hk x)
  refine ⟨f,cf,ok,?_⟩
  have linear : (∫ x, f x * g x ∂μ) = ∫ x, (avg s g x)^2 / avg s q x ∂μ := by
    rw [← project μ cg cf ok]
    apply integral_congr_ae
    filter_upwards with x
    unfold f
    rw [div_mul_eq_mul_div, sq]
  have quadratic : (∫ x, q x * (f x)^2 ∂μ) = ∫ x, (avg s g x)^2 / avg s q x ∂μ := by
    simp_rw [mul_comm (q _) (_ ^ 2)]
    rw [← project μ cq (f:=fun x => (f x)^2) (cf.pow 2) ok₂]
    apply integral_congr_ae
    filter_upwards with x
    have h := pq x
    unfold f
    field_simp
  rw [linear,quadratic]
  ring

theorem dominates (cq : Continuous q) (pos : ∀ x, 0 < q x) (cg : Continuous g) :
    (∫ x, |avg s g x| ∂μ)^2 ≤
      (∫ x, (avg s g x)^2 / avg s q x ∂μ) * (∫ x, q x ∂μ) := by
  let M := ∫ x, |avg s g x| ∂μ
  let Q := ∫ x, q x ∂μ
  have eq : (∫ x, avg s q x ∂μ) = Q := by
    simpa only [one_mul] using
      (project μ cq (continuous_const (y := (1:ℝ))) (s:=s) (fun _ _ _ => rfl))
  have hQ : 0 < Q := by
    obtain ⟨x,_,hx⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty cq.continuousOn
    have le : (∫ _ : X, q x ∂μ) ≤ ∫ y, q y ∂μ :=
      integral_mono (integrable_const _) (int μ cq) (fun y => hx (Set.mem_univ y))
    exact lt_of_lt_of_le (by simpa using pos x) le
  have ca := smooth s cg
  have cb := smooth s cq
  have cd : Continuous (fun x => (avg s g x)^2 / avg s q x) :=
    (ca.pow 2).div cb (fun x => (avg_pos s cq pos x).ne')
  have each (x : X) : 2*M*Q * |avg s g x| ≤
      Q^2 * ((avg s g x)^2 / avg s q x) + M^2 * avg s q x := by
    rw [← sub_le_iff_le_add, ← mul_div_assoc, le_div_iff₀ (avg_pos s cq pos x),
      ← sq_abs (avg s g x)]
    linarith only [sq_nonneg (Q * |avg s g x| - M * avg s q x)]
  have a := (int μ cd).const_mul (Q^2)
  have b := (int μ cb).const_mul (M^2)
  have total := integral_mono ((int μ ca.abs).const_mul (2*M*Q)) (a.add b) each
  change (∫ x, 2*M*Q * |avg s g x| ∂μ) ≤
    ∫ x, Q^2 * ((avg s g x)^2 / avg s q x) + M^2 * avg s q x ∂μ at total
  rw [integral_add a b, integral_const_mul, integral_const_mul, integral_const_mul, eq] at total
  apply le_of_mul_le_mul_left _ hQ
  linarith only [total]

#print axioms attain
#print axioms dominates
end RareResponse
