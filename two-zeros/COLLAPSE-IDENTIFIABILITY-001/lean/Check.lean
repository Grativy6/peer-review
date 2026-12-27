import Disclosure

/-! A client importing the four modules. Three-outcome profiles,
a strict reversal, resource count, calibration and normalization guards. -/
open Outcome
namespace Reader
noncomputable section

def target (i : Fin 3) : ℝ := if i=0 then 1/2 else if i=1 then 1/3 else 1/6

example :
    ∃ cases : Answers (Fin 3) → Input (Fin 3),
      (∀ S, best (1/4) (cases S) = S.val) ∧
      (∀ S, raw (1/4) (cases S) = fun i => 1/24 * target i) ∧
      (∀ b S T, receipt (1/4) b (cases S) = receipt (1/4) b (cases T)) := by
  apply common_receipt
  · intro i; fin_cases i <;> norm_num [target]
  · norm_num [Fin.sum_univ_succ,target]
    split
    · rename_i h; exact absurd h (by decide)
    · norm_num
  · norm_num
  · norm_num
  · intro i; fin_cases i <;> norm_num [target]

example {B : Type} [Fintype B] (tag : Input (Fin 3) → B)
    (read : Record (Fin 3) → B → Finset (Fin 3))
    (ok : ∀ x, read (receipt (1/4) 0 x) (tag x) = best (1/4) x) :
    7 ≤ Fintype.card B := by
  simpa using price (by norm_num : (0:ℝ) ≤ 1/4) 0 tag read ok

example (b : ℝ) : receipt (1/4) b Pair.A = receipt (1/4) b Pair.B :=
  (Pair.same_all b).1

example : best (1/4) Pair.B = {false} := Pair.three_answers.2.1

example : report (1/4) 0 Pair.A true = 2/3 ∧
    report (1/4) 0 (twice Pair.A) true = 24/25 :=
  ⟨(Pair.visible _ Pair.same_raw.1).1,Pair.double_splits.1⟩

example : report (1/4) 0 Pair.B true = 2/3 ∧
    report (1/4) 0 (twice Pair.B) true = 2/5 :=
  ⟨(Pair.visible _ Pair.same_raw.2.1).1,Pair.double_splits.2⟩

example : (∑ i, report (1/4) (1/16) Pair.A i) = 3/4 := by
  rw [sum_rows]
  norm_num [mass,Pair.same_raw.1,Pair.rawPair,Fintype.sum_bool]

example (x y : Input (Fin 3))
    (h : report (1/4) 0 x = report (1/4) 0 y)
    (hh : report (1/4) 0 (twice x) = report (1/4) 0 (twice y)) :
    best (1/4) x = best (1/4) y :=
  (two_runs x y (by norm_num : (0:ℝ) ≤ 1/4) le_rfl h hh).2

end
end Reader

open Outcome Outcome.Disclosure
example (x : Input (Fin 3)) :
    best (1/4) x = Finset.univ.filter (fun i => ∀ j, diagonal (1/4) x j ≤ diagonal (1/4) x i) :=
  by
    rw [entry_reader]
    ext i
    simp only [Finset.mem_filter]

example : receipt (1/4) 0 Pair.A = receipt (1/4) 0 Pair.B ∧
    diagonal (1/4) Pair.A ≠ diagonal (1/4) Pair.B := different_diagonals

example (x : Input Bool) (h : raw (1/4) x = Pair.rawPair)
    (p : x.p true = 667/1000) : false ∈ best (1/4) x ∧ true ∉ best (1/4) x := by
  rw [(threshold x h).2, (threshold x h).1, p]
  norm_num

example : ∃ x y z : Input Bool, (∀ w ∈ [x,y,z],
    |w.p true - 2/3| < 1/1000000 ∧ receipt (1/4) 0 w = receipt (1/4) 0 Pair.tie) ∧
    best (1/4) x = {true} ∧ best (1/4) y = {false} ∧ best (1/4) z = Finset.univ :=
  arbitrarily_close _ (by norm_num)
