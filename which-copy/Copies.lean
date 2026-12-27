import Minimal.Limit
import Minimal.Slots

/- Compare two extensions on the actual slot spaces of Claude's §4.
   d+1 slots in the Lean indexing, with the old vector on the two ends. -/
open IspMinimal
open scoped InnerProductSpace
noncomputable section
namespace Copies
variable {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
variable {d : ℕ}

def ends (hd : 2 ≤ d) (K : Type) [NormedAddCommGroup K] [InnerProductSpace ℂ K] :
    K →ₗᵢ[ℂ] Pw d K :=
  ⟨(Vmap d K).toLinearMap, norm_Vmap (by omega)⟩

def cut (hd : 2 ≤ d) (A : K →L[ℂ] K) : Pw d K →L[ℂ] Pw d K :=
  (ends hd K).toContinuousLinearMap ∘L A ∘L adj (ends hd K)

omit [CompleteSpace K] in
theorem copies (hd : 2 ≤ d) (A : K →L[ℂ] K) (u : K) :
    lift d A (ends hd K u) = ends hd K (A u) := lift_Vmap A u

theorem agree (hd : 2 ≤ d) (A : K →L[ℂ] K) (u : K) :
    cut hd A (ends hd K u) = lift d A (ends hd K u) := by
  change ends hd K (A (adj (ends hd K) (ends hd K u))) = _
  rw [adj_J, copies]

theorem difference (hd : 2 ≤ d) (A : K →L[ℂ] K) (x : Pw d K) :
    (lift d A - cut hd A) x = lift d A (x - proj (ends hd K) x) := by
  rw [sub_apply, map_sub, proj, copies]
  rfl

/-- Sharp even if the old embedded space sees no discrepancy at all. -/
theorem exact_gap (hd : 2 ≤ d) (A : K →L[ℂ] K) :
    ‖lift d A - cut hd A‖ = ‖A‖ := by
  apply le_antisymm
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x => ?_
    rw [difference]
    have he : ‖x - proj (ends hd K) x‖ ≤ ‖x‖ := by
      simpa using norm_sub_proj_le (ends hd K) x 0
    exact ((lift d A).le_of_opNorm_le (norm_lift_le A) _).trans
      (mul_le_mul_of_nonneg_left he (norm_nonneg _))
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun u => ?_
    let i : Fin (d+1) := ⟨1, by omega⟩
    have left : i ≠ 0 := by simp [i]
    have right : i ≠ Fin.last d := by
      intro hi
      have hv := congrArg Fin.val hi
      change 1 = d at hv
      omega
    have hzero : adj (ends hd K) (sing i u) = 0 := by
      apply ext_inner_left ℂ
      intro w
      rw [inner_adj, inner_sing, inner_zero_right]
      change ⟪Vmap d K w i, u⟫_ℂ = _
      rw [Vmap_apply_ne left right, inner_zero_left]
    have hcopy : lift d A (sing i u) = sing i (A u) := by
      refine PiLp.ext fun s => ?_
      rw [lift_apply, sing_apply, sing_apply]
      split <;> simp
    have h := (lift d A - cut hd A).le_opNorm (sing i u)
    rw [difference, proj, hzero, map_zero, sub_zero, hcopy, norm_sing, norm_sing] at h
    exact h

/-- Orthogonality on *both* sides is special to the repeated extension here. -/
theorem product_bound (hd : 2 ≤ d) (A : K →L[ℂ] K) (x y : Pw d K) :
    ‖⟪y, (lift d A - cut hd A) x⟫_ℂ‖ ≤
      ‖y - proj (ends hd K) y‖ * (‖A‖ * ‖x - proj (ends hd K) x‖) := by
  let j := ends hd K
  have star (z w : Pw d K) :
      ⟪w, lift d A z⟫_ℂ = ⟪lift d (ContinuousLinearMap.adjoint A) w, z⟫_ℂ := by
    simp only [PiLp.inner_apply, lift_apply, ContinuousLinearMap.adjoint_inner_left]
  have hz : ⟪proj j y, lift d A (x - proj j x)⟫_ℂ = 0 := by
    rw [star]
    unfold proj j
    rw [copies]
    exact inner_sub_proj _ _ _
  rw [difference]
  change ‖⟪y, lift d A (x - proj j x)⟫_ℂ‖ ≤ _
  rw [← sub_zero ⟪y, lift d A (x - proj j x)⟫_ℂ, ← hz, ← inner_sub_left]
  exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left
    ((lift d A).le_of_opNorm_le (norm_lift_le A) _) (norm_nonneg _))

#print axioms exact_gap
#print axioms product_bound
end Copies
