import APCILeanAudit.Interface
import Residual
import Exceptions

/-! External client of Christopher D. Pang's APCI-LEAN-AR0001.
APC-T01 supplies reachable factorization. APC-T03 transports a
collision. The upstream interface is an unchanged, separate input. -/
open APCILeanAudit Module
namespace ErasureClient

variable {K X Y Z H : Type*} [Field K] [AddCommGroup X] [Module K X]
    [AddCommGroup Y] [Module K Y] [AddCommGroup Z] [Module K Z]
    [AddCommGroup H] [Module K H]

theorem exact_linear (R : X →ₗ[K] Y) (T : X →ₗ[K] Z) :
    ExactOnReachable R T ↔ R.ker ≤ T.ker := by
  rw [exactOnReachable_iff_fiberConstant]
  exact Erasure.fiber_iff R T

theorem exact_test [FiniteDimensional K X] (R : X →ₗ[K] Y) (T : X →ₗ[K] Z) :
    ExactOnReachable R T ↔ finrank K (R.prod T).range = finrank K R.range := by
  rw [exact_linear,Erasure.no_increment]

theorem enough (R : X →ₗ[K] Y) (T : X →ₗ[K] Z) :
    ∃ S : X →ₗ[K] Erasure.Residual R T, ExactOnReachable (R.prod S) T := by
  obtain ⟨S,h⟩ := Erasure.side_attained R T
  exact ⟨S,(exact_linear _ _).mpr h⟩

theorem necessary [FiniteDimensional K X] [FiniteDimensional K H]
    (R : X →ₗ[K] Y) (T : X →ₗ[K] Z) (S : X →ₗ[K] H)
    (ok : ExactOnReachable (R.prod S) T) : finrank K (Erasure.Residual R T) ≤ finrank K H :=
  Erasure.side_lower R T S ((exact_linear _ _).mp ok)

open EightEdges

theorem collision_after {W : Type*} (post : Receipt → W) :
    ¬ ExactOnReachable (post ∘ keep) fourth := by
  intro h
  exact lost (exactOnReachable_implies_fiberConstant h
    (collision_persists_under_postprocessing post (same 0 1)))

theorem changed_question : ExactCertificate keep (fun x => low x 4) :=
  ⟨predictLow,low_survives⟩

theorem extra_edge : ExactCertificate (fun v => (keep v,fourth v)) eighth :=
  ⟨fun r => readEight r.1 r.2,fourth_repairs⟩

theorem both_present : ¬ ExactOnReachable (mixed 1 3) (fun v => low v 2) := by
  intro h
  have a : low first 2 ≠ low flat 2 := by decide
  exact a (exactOnReachable_implies_fiberConstant h first_pair.1)

#print axioms exact_linear
#print axioms exact_test
#print axioms enough
#print axioms necessary
#print axioms collision_after
#print axioms changed_question
#print axioms extra_edge
#print axioms both_present
end ErasureClient
