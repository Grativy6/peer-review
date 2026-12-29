import StandingRoom
/-! Quantitative diagonal dominance with no normalization of the columns.
The same space works for every complex combination of these columns. -/
open scoped InnerProductSpace
noncomputable section
namespace StandingRoom

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {I : Type*} [Fintype I] (v : I → H) {c : ℝ} (hc : 0 < c)
  (size : Fintype.card I * c ≤ (1:ℝ)/2)
  (live : ∀ i, 0 < ‖v i‖)
  (sep : ∀ i j, i ≠ j → ‖inner ℂ (v i) (v j)‖ ≤ c*‖v i‖*‖v j‖)

include hc size live sep
theorem coefficient (a : I → ℂ) (j : I) :
    ‖a j‖*‖v j‖ ≤ 2*‖∑ i, a i • v i‖ := by
  classical
  let U := (Finset.univ : Finset I)
  let amp := fun i => ‖a i‖*‖v i‖
  obtain ⟨k,mem,best⟩ := U.exists_max_image amp ⟨j,Finset.mem_univ j⟩
  let z := fun i => inner ℂ (v k) (a i • v i)
  let p := c*‖v k‖*amp k
  have nn : 0 ≤ amp k := mul_nonneg (norm_nonneg _) (live _).le
  have np : 0 ≤ p := mul_nonneg (mul_pos hc (live _)).le nn
  have diag : ‖z k‖ = ‖v k‖ * amp k := by
    rw [show z k = _ from inner_smul_right (𝕜:=ℂ) (v k) (v k) (a k),
      inner_self_eq_norm_sq_to_K,norm_mul,norm_pow]
    change ‖a k‖ * ‖(‖v k‖:ℂ)‖ ^ 2 = _
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _)]
    unfold amp
    ring
  have row : ‖∑ i ∈ U.erase k, z i‖ ≤ ‖v k‖*amp k/2 := by
    apply (norm_sum_le _ _).trans
    calc
      _ ≤ ∑ _i ∈ U.erase k, p := by
        refine Finset.sum_le_sum fun i hi => ?_
        obtain ⟨ne,hu⟩ := Finset.mem_erase.mp hi
        unfold z
        rw [inner_smul_right,norm_mul]
        have h := mul_le_mul_of_nonneg_left (sep k i ne.symm) (norm_nonneg (a i))
        apply h.trans
        calc
          _ = c*‖v k‖ * amp i := by unfold amp; ring
          _ ≤ p := mul_le_mul_of_nonneg_left (best _ hu) (mul_pos hc (live _)).le
      _ ≤ ∑ _i ∈ U, p :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) (fun _ _ _ => np)
      _ ≤ _ := by
        rw [Finset.sum_const, nsmul_eq_mul]
        unfold U p
        rw [Finset.card_univ]
        linarith only [mul_le_mul_of_nonneg_right size (mul_nonneg (live k).le nn)]
  have tri := norm_sub_le (∑ i ∈ U, z i) (∑ i ∈ U.erase k, z i)
  have id : (∑ i ∈ U, z i) - (∑ i ∈ U.erase k, z i) = z k :=
    sub_eq_of_eq_add ((Finset.sum_erase_add U z mem).symm.trans (add_comm _ _))
  rw [id,diag] at tri
  have all : ‖∑ i ∈ U, z i‖ ≤ ‖v k‖*‖∑ i, a i • v i‖ := by
    unfold z U
    rw [← inner_sum]
    exact norm_inner_le_norm _ _
  refine (best j (Finset.mem_univ j)).trans ?_
  apply le_of_mul_le_mul_left _ (live k)
  linarith only [tri,row,all]

theorem free : LinearIndependent ℂ v := by
  apply Fintype.linearIndependent_iff.mpr
  intro a zero i
  have h := coefficient v hc size live sep a i
  rw [zero,norm_zero,mul_zero] at h
  by_contra ne
  exact (mul_pos (norm_pos_iff.mpr ne) (live i)).not_ge h

theorem whole_span (P : H →L[ℂ] H) {e : ℝ} (he : 0 < e)
    (slow : ∀ i, ‖v i-P (v i)‖ < e*c*‖v i‖) :
    ∀ x ∈ Submodule.span ℂ (Set.range v), ‖x-P x‖ ≤ e*‖x‖ := by
  intro x hx
  obtain ⟨a,rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hx
  let V := ∑ i, a i • v i
  rw [map_sum,← Finset.sum_sub_distrib]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ _i : I, e*c*(2*‖V‖) := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [map_smul,← smul_sub,norm_smul]
      apply (mul_le_mul_of_nonneg_left (slow i).le (norm_nonneg _)).trans
      have h := mul_le_mul_of_nonneg_left (coefficient v hc size live sep a i) (mul_pos he hc).le
      unfold V
      linarith only [h]
    _ ≤ e*‖V‖ := by
      rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
      linarith only [mul_le_mul_of_nonneg_right size (mul_nonneg he.le (norm_nonneg V))]

#print axioms coefficient
#print axioms free
#print axioms whole_span
end StandingRoom
