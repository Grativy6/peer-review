import TwoTimes

namespace TwoTimes
open scoped RealInnerProductSpace
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]
variable {q r : ℝ} {A M L : E → E} {B : E → F} {D : F →ₗ[ℝ] F}

/-- M and L are the second and third visible compressions of a symmetric
block transfer with blocks A, B, C = B* and D. -/
theorem third_residual (C : F → E) (hA : ∀ x y, ⟪A x,y⟫ = ⟪x,A y⟫)
    (adj : ∀ x z, ⟪C z,x⟫ = ⟪z,B x⟫)
    (hM : ∀ x, M x = A (A x) + C (B x))
    (hL : ∀ x, L x = A (M x) + C (B (A x) + D (B x))) (x : E) :
    ⟪L x,x⟫ - 2 * ⟪M x,A x⟫ + ⟪A (A x),A x⟫ = ⟪D (B x),B x⟫ := by
  have ht : ⟪M x,A x⟫ = ⟪A (A x),A x⟫ + ⟪B x,B (A x)⟫ := by
    rw [hM,inner_add_left,adj]
  rw [hL,inner_add_left,hA,adj,inner_add_left,real_inner_comm (B x) (B (A x)),ht]
  ring

private theorem expand_D (D : F →ₗ[ℝ] F) (y z : F) (t : ℝ) :
    ⟪D (t • y - z),t • y - z⟫ =
      t^2 * ⟪D y,y⟫ - t * (⟪D y,z⟫ + ⟪D z,y⟫) + ⟪D z,z⟫ := by
  simp only [map_sub,map_smul,inner_sub_left,inner_sub_right,real_inner_smul_left,
    real_inner_smul_right]
  ring

/-- A third lag can certify the same target while using the SAME hidden
upper bound and no lower bound on D beyond positivity. -/
theorem third_sufficient (hr : 0 < r) (hrq : r < q)
    (pos : ∀ y, 0 ≤ ⟪D y,y⟫) (cap : Cap r (fun y => D y))
    (test : ∀ x, (q-r)*‖B x‖^2 + ⟪D (B x),B x⟫ ≤
      q*(q-r)*(q*‖x‖^2-⟪A x,x⟫)) : Bound q A B (fun y => D y) := by
  intro x y
  have hq := hr.trans hrq
  have t := sub_pos.mpr hrq
  have h1 := mul_le_mul_of_nonneg_left (cap (q • y - B x)) t.le
  have h2 := mul_nonneg hq.le (pos ((q-r) • y - B x))
  have h3 := mul_le_mul_of_nonneg_left (test x) hr.le
  rw [expand_D,complete] at h1
  rw [expand_D] at h2
  apply le_of_mul_le_mul_left _ (mul_pos hr (mul_pos hq t))
  linarith only [h1,h2,h3]

theorem nested (hr : 0 ≤ r) (hrq : r < q) (cap : Cap r (fun y => D y))
    (two : ∀ x, ‖B x‖^2 ≤ (q-r) * (q*‖x‖^2-⟪A x,x⟫)) (x : E) :
    (q-r)*‖B x‖^2 + ⟪D (B x),B x⟫ ≤ q*(q-r)*(q*‖x‖^2-⟪A x,x⟫) := by
  have q0 := hr.trans hrq.le
  linarith only [cap (B x), mul_le_mul_of_nonneg_left (two x) q0]

#print axioms third_residual
#print axioms third_sufficient
#print axioms nested
end TwoTimes

