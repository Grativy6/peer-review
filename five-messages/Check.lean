import Frontier
open Pentagon

example : Exact id shannon := shannon_works

example : shannon 0 = 0 ∧ shannon 1 = 2 ∧ shannon 2 = 4 ∧
    shannon 3 = 1 ∧ shannon 4 = 3 := by decide

example (p : Plan L (Fin 1) (Fin 4)) (h : Works id shannon p) : False := by
  have hn := (necessary p h).2
  norm_num at hn

example : ¬ ∃ p : Plan L (Fin 2) (Fin 2), Works id shannon p := by
  rw [tradeoff]
  decide

example : ∃ p : Plan L (Fin 2) (Fin 3), Works id shannon p :=
  ⟨ask2,ask2_works⟩

example : ∃ p : Plan L (Fin 3) (Fin 2), Works id shannon p :=
  ⟨ask3,ask3_works⟩

example (s : Bool) (b : L) :
    ∃ p : Plan L (Fin 3) (Fin 2), Works id (pattern s b) p :=
  (exact_budget (patterns_work s b) rfl _ _).mpr (by decide)

example (s : Bool) (b : L) :
    ¬ ∃ p : Plan L (Fin 1) (Fin 4), Works id (pattern s b) p := by
  rw [exact_budget (patterns_work s b) (by decide)]
  decide

/-- Words 00 and 24 are both compatible with second output 0.
Their first outputs distinguish them. -/
example : Cell 0 0 0 ∧ Cell 2 2 0 := by decide

example {Q R : Type} [Fintype Q] [Fintype R] (p : Plan L Q R)
    (h : Works id shannon p) : 5 ≤ Fintype.card Q * Fintype.card R :=
  (necessary p h).2
