import Codes

/-! Two internal stations, downstream of the unchanged channel.
The holder of z asks one question of the holder of y. The holder of z
then reconstructs the original message using z and the reply. -/
namespace Pentagon
open Function
variable {M Q R : Type}

structure Plan (M Q R : Type) where
  ask : L → Q
  reply : Q → L → R
  read : R → L → M

abbrev Works (a b : M → L) (P : Plan M Q R) : Prop :=
  ∀ i y z, Hear (a i) y → Hear (b i) z → P.read (P.reply (P.ask z) y) z = i

theorem works_exact {a b : M → L} {P : Plan M Q R} (h : Works a b P) : Exact a b := by
  rintro i j ⟨y,hi,hj⟩ ⟨z,ki,kj⟩
  exact (h i y z hi ki).symm.trans (h j y z hj kj)

theorem to_shannon [Fintype M] {a b : M → L} (five : Fintype.card M = 5)
    (P : Plan M Q R) (h : Works a b P) :
    ∃ P' : Plan L Q R, Works id shannon P' := by
  obtain ⟨order,s,t,h1,h2⟩ := all_codes a b (works_exact h) five
  refine ⟨⟨fun z => P.ask (push s t z),P.reply,fun r z => order (P.read r (push s t z))⟩,?_⟩
  intro i y z hy hz
  have first : Hear (a (order.symm i)) y := by rw [h1,order.apply_symm_apply]; exact hy
  have second : Hear (b (order.symm i)) (push s t z) := by
    rw [h2,order.apply_symm_apply,restore_read];exact hz
  exact (congrArg order (h _ _ _ first second)).trans (order.apply_symm_apply _)

theorem from_shannon [Fintype M] {a b : M → L} (ok : Exact a b) (five : Fintype.card M = 5)
    (P : Plan L Q R) (h : Works id shannon P) :
    ∃ P' : Plan M Q R, Works a b P' := by
  obtain ⟨order,s,t,h1,h2⟩ := all_codes a b ok five
  refine ⟨⟨fun z => P.ask (pull s t z),P.reply,fun r z => order.symm (P.read r (pull s t z))⟩,?_⟩
  intro i y z hy hz
  rw [h1] at hy
  rw [h2,normalize_read] at hz
  exact (congrArg order.symm (h (order i) _ _ hy hz)).trans (order.symm_apply_apply i)

abbrev Cell (x y z : L) := Hear x y ∧ Hear (shannon x) z

/-- Mark (i+1, 2i). In each pair of distinct marked cells, at least
one crossed cell is legal and requires a different answer in that column. -/
abbrev Cross (i j : L) :=
  ∃ m : L, m ≠ i ∧ Cell m (j+1) (shannon i)

theorem crossing : ∀ i j : L, i ≠ j → Cross i j ∨ Cross j i := by decide +kernel

def transcript (P : Plan L Q R) (i : L) :=
  (P.ask (shannon i), P.reply (P.ask (shannon i)) (i+1))

theorem transcript_injective (P : Plan L Q R) (h : Works id shannon P) :
    Injective (transcript P) := by
  have no (i j : L) (eq : transcript P i = transcript P j) (cross : Cross i j) : False := by
    obtain ⟨m,ne,y,z⟩ := cross
    have e := h m _ _ y z
    obtain ⟨ask,reply⟩ := Prod.mk.inj eq
    rw [ask,← reply] at e
    exact ne (e.symm.trans (h i _ _ (Or.inr rfl) (Or.inl rfl)))
  intro i j eq
  by_contra ne
  exact (crossing i j ne).elim (no i j eq) (no j i eq.symm)

theorem early_injective (P : Plan L Q R) (h : Works id shannon P) (q : Q)
    (constant : ∀ z, P.ask z = q) : Injective (P.reply q) := by
  intro y t eq
  have inj := transcript_injective P h
  have back : ∀ k : L, k-1+1=k := by decide
  have e : y-1 = t-1 := by
    apply inj
    simp only [transcript,constant,back,eq]
  exact (back y).symm.trans ((congrArg (·+1) e).trans (back t))

theorem answer_two (P : Plan L Q R) (h : Works id shannon P) :
    P.reply (P.ask 0) 0 ≠ P.reply (P.ask 0) 2 := by
  have a := h 0 0 0 (by decide) (by decide)
  have b := h 2 2 0 (by decide) (by decide)
  intro e
  rw [e,b] at a
  exact absurd a (by decide)

theorem necessary [Fintype Q] [Fintype R] (P : Plan L Q R) (h : Works id shannon P) :
    2 ≤ Fintype.card R ∧ 5 ≤ Fintype.card Q * Fintype.card R := by
  have c := Fintype.card_le_of_injective _ (transcript_injective P h)
  refine ⟨?_,by simpa [L] using c⟩
  let _ : Nontrivial R := ⟨_,_,answer_two P h⟩
  exact Fintype.one_lt_card

theorem every_code_lower [Fintype M] [Fintype Q] [Fintype R]
    {a b : M → L} (five : Fintype.card M = 5) (P : Plan M Q R) (h : Works a b P) :
    2 ≤ Fintype.card R ∧ 5 ≤ Fintype.card Q * Fintype.card R := by
  obtain ⟨P',h'⟩ := to_shannon five P h
  exact necessary P' h'

#print axioms to_shannon
#print axioms from_shannon
#print axioms transcript_injective
#print axioms early_injective
#print axioms answer_two
#print axioms necessary
#print axioms every_code_lower
end Pentagon
