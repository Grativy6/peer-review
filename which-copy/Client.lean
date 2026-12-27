import OneTail
import Minimal.Construction
import Statement

/- Alternate last step for Claude's Theorem 1.1.
   This client uses the upstream construction and the upstream problem statement.
   No import of Minimal.Main, Solution or Challenge. -/
open Polynomial IspMinimal
open scoped InnerProductSpace
namespace OneTail

private theorem unitVector (M : Submodule ℂ ℓ2) (h : M ≠ ⊥) :
    ∃ v ∈ M, ‖v‖ = 1 := by
  obtain ⟨u, hu, h0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
  let c : ℂ := (‖u‖ : ℂ)⁻¹
  refine ⟨c • u, M.smul_mem _ hu, ?_⟩
  simp [norm_smul, c, norm_ne_zero_iff.mpr h0]

private theorem preserved (M : Submodule ℂ ℓ2) (T : ℓ2 →L[ℂ] ℓ2)
    (invar : ∀ v ∈ M, T v ∈ M) (v : ℓ2) (hv : v ∈ M) (p : ℂ[X]) :
    aeval T p v ∈ M := by
  induction p using Polynomial.induction_on with
  | C a =>
    rw [aeval_C, Algebra.algebraMap_eq_smul_one]
    exact M.smul_mem a hv
  | add p q hp hq =>
    rw [map_add]
    exact M.add_mem hp hq
  | monomial n a ih =>
    rw [pow_succ', ← mul_assoc, mul_comm (C a) X, mul_assoc, map_mul, aeval_X]
    exact invar _ ih

/-- Same public target, via the positive unit-ball witness. -/
theorem onL2 : Statement.OnL2 := by
  obtain ⟨J, hJ⟩ := exists_embed tower.K tower.V tower.rank_lt
  obtain ⟨T, hT⟩ := tower.exists_limit J hJ
  refine ⟨T, ?_⟩
  intro M closed invar
  by_cases zero : M = ⊥
  · exact Or.inl zero
  right
  by_contra proper
  let : CompleteSpace M := closed.completeSpace_coe
  have nonzero : Mᗮ ≠ ⊥ := mt Submodule.orthogonal_eq_bot_iff.mp proper
  obtain ⟨x, hxm, hx⟩ := unitVector M zero
  obtain ⟨y, hym, hy⟩ := unitVector Mᗮ nonzero
  obtain ⟨B, ⟨⟨p, rfl⟩, _⟩, hit⟩ := positive hJ hT x y hx hy
  have vanishes := Submodule.inner_left_of_mem_orthogonal
    (preserved M T invar x hxm (X^2*p)) hym
  rw [vanishes, Complex.zero_re] at hit
  exact lt_irrefl _ hit

#print axioms onL2
end OneTail
