import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Prod

/-! Vector-space model of the part of a target hidden by a receipt.
The dimension lower bound permits a nonlinear decoder of both readings.
A linear side observation into the ambiguity space attains the bound. -/
noncomputable section
open Module LinearMap
namespace Erasure

variable {K X Y Z H : Type*} [Field K]
  [AddCommGroup X] [Module K X] [AddCommGroup Y] [Module K Y]
  [AddCommGroup Z] [Module K Z] [AddCommGroup H] [Module K H]

abbrev Residual (R : X →ₗ[K] Y) (T : X →ₗ[K] Z) : Submodule K Z :=
  (T.domRestrict R.ker).range

theorem fiber_iff (R : X →ₗ[K] Y) (T : X →ₗ[K] Z) :
    (∀ x y, R x = R y → T x = T y) ↔ R.ker ≤ T.ker := by
  constructor
  · intro h x hx
    exact mem_ker.mpr (by simpa only [map_zero] using h x 0 ((mem_ker.mp hx).trans (map_zero R).symm))
  · intro h x y e
    apply sub_eq_zero.mp
    rw [← map_sub]
    exact mem_ker.mp (h (mem_ker.mpr (by rw [map_sub,e,sub_self])))

theorem one_fiber (R : X →ₗ[K] Y) (T : X →ₗ[K] Z) (x : X) (z : Z) :
    (∃ y, R y = R x ∧ T y = z) ↔ z - T x ∈ Residual R T := by
  constructor
  · rintro ⟨y,e,rfl⟩
    exact ⟨⟨y-x,mem_ker.mpr (by rw [map_sub,e,sub_self])⟩,map_sub T y x⟩
  · rintro ⟨⟨d,hd⟩,he⟩
    change T d = z-T x at he
    exact ⟨d+x,by rw [map_add,mem_ker.mp hd,zero_add],by rw [map_add,he,sub_add_cancel]⟩

theorem residual_zero (R : X →ₗ[K] Y) (T : X →ₗ[K] Z) :
    Residual R T = ⊥ ↔ R.ker ≤ T.ker := by
  constructor
  · intro e x hx
    have m : T x ∈ Residual R T := ⟨⟨x,hx⟩,rfl⟩
    rw [e] at m
    exact mem_ker.mpr (by simpa using m)
  · intro h
    apply eq_bot_iff.mpr
    rintro z ⟨⟨x,hx⟩,rfl⟩
    exact mem_ker.mp (h hx)

/-- A change of codomain by extension of a map on the kernel is allowed
here because the ambient objects are vector spaces over a field. -/
theorem side_attained (R : X →ₗ[K] Y) (T : X →ₗ[K] Z) :
    ∃ S : X →ₗ[K] Residual R T, (R.prod S).ker ≤ T.ker := by
  obtain ⟨S,h⟩ := (T.domRestrict R.ker).rangeRestrict.exists_extend
  refine ⟨S,?_⟩
  rw [ker_prod R S]
  intro x hx
  have eq := LinearMap.congr_fun h (⟨x,hx.1⟩ : R.ker)
  have e : S x = 0 := mem_ker.mp hx.2
  change S x = _ at eq
  rw [e] at eq
  exact mem_ker.mpr (congrArg Subtype.val eq.symm)

variable [FiniteDimensional K X]

theorem increment (R : X →ₗ[K] Y) (T : X →ₗ[K] Z) :
    finrank K (R.prod T).range = finrank K R.range + finrank K (Residual R T) := by
  have a := R.finrank_range_add_finrank_ker
  have b := (R.prod T).finrank_range_add_finrank_ker
  have c := (T.domRestrict R.ker).finrank_range_add_finrank_ker
  have e := (Submodule.equivMapOfInjective R.ker.subtype R.ker.subtype_injective
    (T.ker.comap R.ker.subtype)).finrank_eq
  rw [Submodule.map_comap_subtype] at e
  rw [ker_domRestrict,e] at c
  rw [ker_prod] at b
  unfold Residual
  omega

theorem no_increment (R : X →ₗ[K] Y) (T : X →ₗ[K] Z) :
    finrank K (R.prod T).range = finrank K R.range ↔ R.ker ≤ T.ker := by
  rw [increment,Nat.add_eq_left,Submodule.finrank_eq_zero,residual_zero]

theorem side_lower (R : X →ₗ[K] Y) (T : X →ₗ[K] Z) (S : X →ₗ[K] H)
    [FiniteDimensional K H] (ok : (R.prod S).ker ≤ T.ker) :
    finrank K (Residual R T) ≤ finrank K H := by
  have h : (T.domRestrict R.ker).ker ≥ (S.domRestrict R.ker).ker := by
    rw [ker_prod] at ok
    intro x hx
    exact mem_ker.mpr (mem_ker.mp (ok ⟨x.2,mem_ker.mpr (mem_ker.mp hx)⟩))
  have e := Submodule.finrank_mono h
  have t := (T.domRestrict R.ker).finrank_range_add_finrank_ker
  have s := (S.domRestrict R.ker).finrank_range_add_finrank_ker
  have q := (S.domRestrict R.ker).range.finrank_le
  unfold Residual
  omega

#print axioms fiber_iff
#print axioms one_fiber
#print axioms residual_zero
#print axioms side_attained
#print axioms increment
#print axioms no_increment
#print axioms side_lower
end Erasure
