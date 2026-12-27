import Mathlib.LinearAlgebra.Lagrange
import Mathlib.RingTheory.Polynomial.DegreeLT
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Prod

/-! A family of linear readings. The first n coefficients are evaluated
as a polynomial. Each edge can independently choose how much of the last
coordinate it carries. Uniform rank error is at most one for every set. -/
noncomputable section
namespace Panels
open Polynomial Module LinearMap

variable {K : Type*} [Field K] [DecidableEq K]

abbrev Low (K : Type*) [Field K] (n : ℕ) := ↥(degreeLT K n)

def readLow (n : ℕ) (s : Finset K) : Low K n →ₗ[K] (s → K) where
  toFun p x := p.val.eval x.val
  map_add' p q := by funext; simp
  map_smul' a p := by funext; simp [eval_smul]

def readAll (n : ℕ) (s : Finset K) (gain : K → K) :
    (Low K n × K) →ₗ[K] (s → K) where
  toFun p x := p.1.val.eval x.val + gain x.val * p.2
  map_add' p q := by funext; simp [mul_add]; abel
  map_smul' a p := by funext; simp [eval_smul,mul_add,mul_left_comm]

theorem low_dim (K : Type*) [Field K] (n : ℕ) : finrank K (Low K n) = n := by
  rw [(degreeLTEquiv K n).finrank_eq,finrank_pi,Fintype.card_fin]

theorem small (n : ℕ) (s : Finset K) (h : s.card ≤ n) :
    Function.Surjective (readLow n s) := by
  let e : Low K s.card ≃ₗ[K] (s → K) := Lagrange.funEquivDegreeLT (v:=fun x : K => x) (Set.injOn_id (s : Set K))
  intro y
  obtain ⟨p,hp⟩ := e.surjective y
  exact ⟨⟨p.val,degreeLT_mono h p.property⟩,hp⟩

omit [DecidableEq K] in
theorem large (n : ℕ) (s : Finset K) (h : n ≤ s.card) :
    Function.Injective (readLow n s) := by
  intro p q he
  apply Subtype.ext
  refine eq_of_degrees_lt_of_eval_index_eq s (v:=fun x : K => x) (Set.injOn_id (s : Set K))
    (mem_degreeLT.mp (degreeLT_mono h p.property))
    (mem_degreeLT.mp (degreeLT_mono h q.property)) ?_
  exact fun x hx => congrFun he ⟨x,hx⟩

theorem low_rank (n : ℕ) (s : Finset K) :
    finrank K (readLow n s).range = min n s.card := by
  rcases le_total s.card n with h|h
  · rw [range_eq_top.mpr (small n s h),min_eq_right h]
    simp
  · have e := (readLow n s).finrank_range_add_finrank_ker
    rw [ker_eq_bot.mpr (large n s h),low_dim] at e
    simpa [min_eq_left h] using e

theorem every_subset (n : ℕ) (s : Finset K) (gain : K → K) :
    let r := finrank K (readAll n s gain).range
    r ≤ min (n+1) s.card ∧ min (n+1) s.card ≤ r+1 := by
  have inc : (readLow n s).range ≤ (readAll n s gain).range := by
    rintro z ⟨p,rfl⟩
    refine ⟨(p,0),?_⟩
    funext x
    simp [readAll,readLow]
  have a := Submodule.finrank_mono inc
  rw [low_rank] at a
  have b := (readAll n s gain).finrank_range_le
  rw [finrank_prod,low_dim,finrank_self] at b
  have c := (readAll n s gain).range.finrank_le
  rw [finrank_pi,Fintype.card_coe] at c
  dsimp
  omega

theorem all_blind (n : ℕ) (s : Finset K) (gain : K → K)
    (h : ∀ x ∈ s, gain x = 0) :
    finrank K (readAll n s gain).range = min n s.card := by
  have eq : (readAll n s gain).range = (readLow n s).range := by
    ext y
    constructor
    · rintro ⟨⟨p,u⟩,rfl⟩
      refine ⟨p,?_⟩
      funext x
      simp [readAll,readLow,h x.val x.property]
    · rintro ⟨p,rfl⟩
      refine ⟨(p,0),?_⟩
      funext x
      simp [readAll,readLow]
  rw [eq,low_rank]

theorem one_more (n : ℕ) (s : Finset K) (gain : K → K) (size : n ≤ s.card)
    (h : ∀ x ∈ s, gain x = 0) (u : K) (good : gain u ≠ 0) :
    Function.Injective (readAll n (insert u s) gain) := by
  rintro ⟨p,d⟩ ⟨q,e⟩ he
  have eq : p = q := by
    apply large n s size
    funext i
    have v := congrFun he ⟨i.val,Finset.mem_insert_of_mem i.property⟩
    simpa [readAll,readLow,h i.val i.property] using v
  subst q
  have v := congrFun he ⟨u,Finset.mem_insert_self _ _⟩
  have k : gain u * d = gain u * e := by simpa [readAll] using v
  rw [mul_left_cancel₀ good k]

#print axioms low_rank
#print axioms every_subset
#print axioms all_blind
#print axioms one_more
end Panels
