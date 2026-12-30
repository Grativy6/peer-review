import Optimum
/-! The gain over the absolute mean is exactly the variance of a magnitude
under the projected price distribution. Write the identity without divisions by zero. -/
open MeasureTheory BothTurns Pool
noncomputable section
namespace RareResponse
set_option maxHeartbeats 900000
variable {X : Type*} [Group X] [TopologicalSpace X] [IsTopologicalGroup X]
    [CompactSpace X] [T2Space X] [SecondCountableTopology X]
    [MeasurableSpace X] [BorelSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]
    (s : Set X) {q g : X → ℝ}

theorem bonus (cq : Continuous q) (pos : ∀ x, 0 < q x) (cg : Continuous g) :
    let Q := ∫ x, q x ∂μ
    let M := ∫ x, |avg s g x| ∂μ
    Q * (∫ x, (avg s g x)^2 / avg s q x ∂μ) - M^2 =
      ∫ x, (Q * |avg s g x| - M * avg s q x)^2 / (Q * avg s q x) ∂μ := by
  intro Q M
  have eq : (∫ x, avg s q x ∂μ) = Q := by
    simpa only [one_mul] using
      (project μ cq (continuous_const (y := (1:ℝ))) (s:=s) (fun _ _ _ => rfl))
  have hQ : 0 < Q := by
    obtain ⟨x,_,hx⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty cq.continuousOn
    have le : (∫ _ : X, q x ∂μ) ≤ ∫ y, q y ∂μ :=
      integral_mono (integrable_const _) (int μ cq) (fun y => hx (Set.mem_univ y))
    exact lt_of_lt_of_le (by simpa using pos x) le
  have h (x : X) :
      (Q * |avg s g x| - M * avg s q x)^2 / (Q * avg s q x) =
        Q * ((avg s g x)^2 / avg s q x) - 2*M * |avg s g x| + (M^2/Q) * avg s q x := by
    have hp := avg_pos s cq pos x
    rw [← sq_abs (avg s g x)]
    field_simp
    ring
  have i := (int μ (f:=fun x => (avg s g x)^2 / avg s q x)
    (((smooth s cg).pow 2).div (smooth s cq) (fun x => (avg_pos s cq pos x).ne'))).const_mul Q
  have j := (int μ (smooth s cg).abs).const_mul (2*M)
  have k := (int μ (smooth s cq)).const_mul (M^2/Q)
  simp_rw [h]
  have ij : Integrable (fun x => Q * ((avg s g x)^2 / avg s q x) - 2*M * |avg s g x|) μ := i.sub j
  rw [integral_add ij k,integral_sub i j,integral_const_mul,integral_const_mul,
    integral_const_mul,eq,div_mul_cancel₀ _ hQ.ne']
  unfold M
  ring

#print axioms bonus
end RareResponse
