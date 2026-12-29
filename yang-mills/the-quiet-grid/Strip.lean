import TorusProbes
import Price

/-! Remove a fast subspace before the finite Wilson test.
The reduced space is a projected image, which need not be an intersection.
The argument does not require either space to reduce the transfer. -/
open YM.Wilson YM.OperatorForm ProbeBridge
open scoped InnerProductSpace
noncomputable section
namespace Strip
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  (S : V →L[ℂ] V) (C L : Submodule ℂ V) [C.HasOrthogonalProjection]

def rest := L.map Cᗮ.starProjection.toLinearMap

theorem test (y : V) (h : y ∈ (rest C L)ᗮ) :
    Cᗮ.starProjection y ∈ Lᗮ := by
  apply (Submodule.mem_orthogonal L _).mpr
  intro x hx
  have hx' : Cᗮ.starProjection x ∈ rest C L := ⟨x,hx,rfl⟩
  have o := Submodule.inner_right_of_mem_orthogonal hx' h
  have a := Submodule.starProjection_inner_eq_zero (K:=Cᗮ) x _
    (Cᗮ.starProjection_apply_mem y)
  have b := Submodule.inner_right_of_mem_orthogonal
    (Cᗮ.starProjection_apply_mem x) (Submodule.sub_starProjection_mem_orthogonal (K:=Cᗮ) y)
  rw [inner_sub_left] at a
  rw [inner_sub_right,o] at b
  rw [sub_eq_zero.mp a,← sub_eq_zero.mp b]

theorem range (x : V) (hx : x ∈ rest C L) : x ∈ Cᗮ := by
  obtain ⟨y,_,rfl⟩ := hx
  exact Cᗮ.starProjection_apply_mem y

theorem transfer {e d : ℝ} (he : 0 ≤ e) (hd : 0 ≤ d)
    (fast : ∀ x ∈ C, ‖S x‖ ≤ d*‖x‖) (tail : ∀ x ∈ Lᗮ, ‖S x‖ ≤ e*‖x‖)
    (y : V) (hy : y ∈ (rest C L)ᗮ) :
    ‖S y‖ ≤ (d+e)*‖y‖ := by
  have t := fast _ (C.starProjection_apply_mem y)
  have u := tail _ (test C L y hy)
  have m := t.trans (mul_le_mul_of_nonneg_left (C.norm_starProjection_apply_le _) hd)
  have n := u.trans (mul_le_mul_of_nonneg_left (Cᗮ.norm_starProjection_apply_le _) he)
  have b := (norm_add_le _ _).trans (add_le_add m n)
  rw [← map_add,Submodule.starProjection_add_starProjection_orthogonal,← add_mul] at b
  exact b

variable [CompleteSpace V]
theorem surviving_test (D : V →ₗ.[ℂ] V) (Ω : V)
    {a m : ℝ} (ha : 0 < a) (hm : 0 < m) (small : a*m ≤ 1/2)
    (phys : VacuumHamiltonian S a Ω D) (ne : (positiveEnergies D).Nonempty)
    (vac : Ω ∈ Cᗮ)
    (original : ReadsBand S D Ω L a (m/2))
    (fast : ∀ x ∈ C, ‖S x‖ ≤ a*m/4*‖x‖) :
    ReadsBand S D Ω (rest C L) a m := by
  obtain ⟨mem,fd,tail,_⟩ := original
  have keep : Ω ∈ rest C L := ⟨Ω,mem,Submodule.starProjection_eq_self_iff.mpr vac⟩
  have f : FiniteDimensional ℂ (rest C L) := by unfold rest; infer_instance
  apply readout S D Ω _ keep ha hm small phys ne
  intro y hy
  have t := transfer S C L (by positivity : 0 ≤ a*(m/2)/2)
    (by positivity : 0 ≤ a*m/4) fast tail y hy
  exact t.trans_eq (by ring)

#print axioms test
#print axioms range
#print axioms transfer
#print axioms surviving_test
end Strip

