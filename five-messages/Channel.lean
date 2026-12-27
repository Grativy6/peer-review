import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! Shannon (1956), Fig. 2. Number the five output rows from zero.
Only support matters. Uses are independent in the sense that every
pair of allowed outputs is possible. -/
namespace Pentagon
open Finset Function
abbrev L := Fin 5
abbrev Hear (x y : L) : Prop := y = x ∨ y = x+1
abbrev Near (x y : L) : Prop := ∃ t, Hear x t ∧ Hear y t

variable {M : Type}

def Exact (a b : M → L) : Prop :=
  ∀ i j, Near (a i) (a j) → Near (b i) (b j) → i = j

lemma triple : ∀ x y z : L, Near x y ∨ Near x z ∨ Near y z := by decide +kernel

theorem single_use {s : Finset M} (b : M → L)
    (h : ∀ i ∈ s, ∀ j ∈ s, Near (b i) (b j) → i = j) : s.card ≤ 2 := by
  by_contra! bad
  obtain ⟨x,hx,y,hy,z,hz,n,m,l⟩ := two_lt_card.mp bad
  rcases triple (b x) (b y) (b z) with a|a|a
  · exact n (h x hx y hy a)
  · exact m (h x hx z hz a)
  · exact l (h y hy z hz a)

variable [Fintype M]
def row (a : M → L) (x : L) := univ.filter (fun i => a i = x)

theorem two_rows (a b : M → L) (h : Exact a b) (x : L) :
    (row a x).card + (row a (x+1)).card ≤ 2 := by
  classical
  have ne : ∀ k : L, k ≠ k+1 := by decide
  have dis : Disjoint (row a x) (row a (x+1)) := by
    rw [disjoint_left]
    intro i hi hj
    exact ne x ((mem_filter.mp hi).2.symm.trans (mem_filter.mp hj).2)
  rw [← card_union_of_disjoint dis]
  have hear (i) (hi : i ∈ row a x ∪ row a (x+1)) : Hear (a i) (x+1) := by
    rcases mem_union.mp hi with k|k
    · exact Or.inr (congrArg (·+1) (mem_filter.mp k).2.symm)
    · exact Or.inl (mem_filter.mp k).2.symm
  exact single_use b fun i hi j hj => h i j ⟨x+1,hear i hi,hear j hj⟩

theorem count_rows (a : M → L) :
    (row a 0).card + (row a 1).card + (row a 2).card + (row a 3).card +
      (row a 4).card = Fintype.card M := by
  have h : ∑ i : L, (row a i).card = Fintype.card M := by
    simpa [row] using sum_card_fiberwise_eq_card_filter univ univ a
  simpa [Fin.sum_univ_succ,add_assoc] using h

theorem cycle_bounds (a b : M → L) (h : Exact a b) :
    Fintype.card M ≤ 5 ∧ (Fintype.card M = 5 → ∀ i, (row a i).card = 1) := by
  have r := count_rows a
  have h0 : (row a 0).card+(row a 1).card ≤ 2 := two_rows a b h 0
  have h1 : (row a 1).card+(row a 2).card ≤ 2 := two_rows a b h 1
  have h2 : (row a 2).card+(row a 3).card ≤ 2 := two_rows a b h 2
  have h3 : (row a 3).card+(row a 4).card ≤ 2 := two_rows a b h 3
  have h4 : (row a 4).card+(row a 0).card ≤ 2 := two_rows a b h 4
  refine ⟨by omega,?_⟩
  intro eq i
  fin_cases i
  · change (row a 0).card = 1; omega
  · change (row a 1).card = 1; omega
  · change (row a 2).card = 1; omega
  · change (row a 3).card = 1; omega
  · change (row a 4).card = 1; omega

theorem at_most_five (a b : M → L) (h : Exact a b) : Fintype.card M ≤ 5 :=
  (cycle_bounds a b h).1

theorem each_used (a b : M → L) (h : Exact a b) (five : Fintype.card M = 5) :
    Bijective a ∧ Bijective b := by
  have once (u v : M → L) (ok : Exact u v) : Bijective u := by
    apply (Fintype.bijective_iff_injective_and_card u).mpr
    refine ⟨?_,by simpa [L] using five⟩
    intro i j eq
    have le : (row u (u j)).card ≤ 1 := ((cycle_bounds u v ok).2 five (u j)).le
    exact card_le_one.mp le i (mem_filter.mpr ⟨mem_univ _,eq⟩)
      j (mem_filter.mpr ⟨mem_univ _,rfl⟩)
  exact ⟨once a b h,once b a (fun i j g f => h i j f g)⟩

/-- For a full code, any pair of messages can be confused in at least
one coordinate. This is the other direction from the zero-error condition. -/
theorem covers (a b : M → L) (h : Exact a b) (five : Fintype.card M = 5)
    (i j : M) : Near (a i) (a j) ∨ Near (b i) (b j) := by
  have mid : ∀ x y : L, ¬Near x y → ∃ z : L, x ≠ z ∧ y ≠ z ∧ Near x z ∧ Near y z := by
    decide +kernel
  by_cases close : Near (a i) (a j)
  · exact Or.inl close
  obtain ⟨z,ni,nj,ci,cj⟩ := mid (a i) (a j) close
  obtain ⟨k,hk⟩ := (each_used a b h five).1.2 z
  subst z
  rcases triple (b i) (b j) (b k) with t|t|t
  · exact Or.inr t
  · exact (ni (congrArg a (h _ _ ci t))).elim
  · exact (nj (congrArg a (h _ _ cj t))).elim

def shannon (i : L) : L := 2*i

theorem shannon_works : Exact id shannon := by
  unfold Exact
  decide +kernel

#print axioms two_rows
#print axioms at_most_five
#print axioms each_used
#print axioms covers
#print axioms shannon_works
#print axioms single_use
end Pentagon
