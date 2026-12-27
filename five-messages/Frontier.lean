import Questions
import Mathlib.Data.Fin.VecNotation

namespace Pentagon

/-! In these tables, reply rows are indexed by the question and then y.
Decoder rows are indexed by z and then the reply. Default cells do not
affect the theorem: Works checks every reachable input/output pair. -/

def keep : Plan L (Fin 1) (Fin 5) where
  ask _ := 0
  reply _ y := y
  read r z := (![![0,0,2,2,0], ![0,0,0,3,3], ![0,1,1,3,3],
    ![4,1,1,0,4], ![4,0,2,2,4]] : L → L → L) z r

def ask2 : Plan L (Fin 2) (Fin 3) where
  ask := ![0,0,0,1,1]
  reply := ![![0,0,1,2,2],![0,1,1,1,0]]
  read r z := (![![0,2,2],![0,0,3],![1,1,3],![4,1,0],![4,2,0]] : L → Fin 3 → L) z r

def ask3 : Plan L (Fin 3) (Fin 2) where
  ask := ![0,0,1,1,2]
  reply := ![![0,0,1,1,1],![0,1,1,0,0],![0,0,1,1,0]]
  read r z := (![![0,2],![0,3],![3,1],![4,1],![4,2]] : L → Fin 2 → L) z r

theorem keep_works : Works id shannon keep := by decide +kernel
theorem ask2_works : Works id shannon ask2 := by decide +kernel
theorem ask3_works : Works id shannon ask3 := by decide +kernel

/-- Embed into larger alphabets. Bigger unused reply names can decode arbitrarily. -/
theorem grow {q r u v : ℕ} (P : Plan L (Fin q) (Fin r))
    (ok : Works id shannon P) (hq : q ≤ u) (hr : r ≤ v) :
    ∃ T : Plan L (Fin u) (Fin v), Works id shannon T := by
  let ask (z : L) := Fin.castLE hq (P.ask z)
  let reply (k : Fin u) (y : L) : Fin v :=
    if h : k.val < q then Fin.castLE hr (P.reply ⟨k.val,h⟩ y) else
      Fin.castLE hr (P.reply (P.ask 0) y)
  let read (t : Fin v) (z : L) : L :=
    if h : t.val < r then P.read ⟨t.val,h⟩ z else 0
  refine ⟨⟨ask,reply,read⟩,?_⟩
  intro i y z hi hj
  simpa [ask,reply,read] using ok i y z hi hj

theorem tradeoff (q r : ℕ) :
    (∃ P : Plan L (Fin q) (Fin r), Works id shannon P) ↔ 2 ≤ r ∧ 5 ≤ q*r := by
  constructor
  · rintro ⟨P,h⟩
    simpa using necessary P h
  · rintro ⟨hr,hp⟩
    by_cases h : 3 ≤ q
    · exact grow ask3 ask3_works h hr
    match q with
    | 0 => simp at hp
    | 1 => exact grow keep keep_works le_rfl (by simpa using hp)
    | 2 => exact grow ask2 ask2_works le_rfl (by omega)
    | n+3 => omega

/-- Sharp on all five-message codes. -/
theorem exact_budget {M : Type} [Fintype M] {a b : M → L} (ok : Exact a b)
    (five : Fintype.card M = 5) (q r : ℕ) :
    (∃ P : Plan M (Fin q) (Fin r), Works a b P) ↔ 2 ≤ r ∧ 5 ≤ q*r := by
  constructor
  · rintro ⟨P,h⟩
    simpa using every_code_lower five P h
  · intro h
    obtain ⟨P,hP⟩ := (tradeoff q r).mpr h
    exact from_shannon ok five P hP

def independent (b : Bool) : L := if b then 2 else 0
def readPair : Plan (Bool × Bool) (Fin 1) Bool where
  ask _ := 0
  reply _ y := decide (y = 2 ∨ y = 3)
  read r z := (r,decide (z = 2 ∨ z = 3))

theorem four_fit :
    Works (fun i => independent i.1) (fun i => independent i.2) readPair := by
  rintro ⟨u,v⟩
  revert u v
  decide +kernel

theorem four_ceiling {M R : Type} [Fintype M] [Fintype R] {a b : M → L}
    (P : Plan M (Fin 1) R) (ok : Works a b P) (small : Fintype.card R < 5) :
    Fintype.card M ≤ 4 := by
  have h := at_most_five a b (works_exact ok)
  by_contra! large
  have wrong := (every_code_lower (by omega : Fintype.card M = 5) P ok).2
  simp at wrong
  omega

#print axioms keep_works
#print axioms ask2_works
#print axioms ask3_works
#print axioms tradeoff
#print axioms exact_budget
#print axioms four_fit
#print axioms four_ceiling
end Pentagon
