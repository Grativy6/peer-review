import Cases

/-! What changes when a reader gets actual entries or an exact prior?
These results concern positive inputs in a finite mathematical model.
An author's undocumented intentions are not variables in this model. -/
noncomputable section
open Real Finset
namespace Outcome.Disclosure

variable {I : Type} [Fintype I]

def diagonal (e : ℝ) (x : Input I) (i : I) := exp (-loss e x i / 2)

theorem entry_order (e : ℝ) (x : Input I) (i j : I) :
    loss e x i ≤ loss e x j ↔ diagonal e x j ≤ diagonal e x i := by
  unfold diagonal
  rw [Real.exp_le_exp]
  constructor <;> intro h <;> linarith

theorem entry_reader (e : ℝ) (x : Input I) :
    best e x = univ.filter (fun i => ∀ j, diagonal e x j ≤ diagonal e x i) := by
  ext i
  simp only [best,mem_filter,mem_univ,true_and,entry_order]

theorem known_entries (e : ℝ) (x y : Input I)
    (h : diagonal e x = diagonal e y) : best e x = best e y := by
  rw [entry_reader,entry_reader e y,h]

open Outcome.Pair

theorem different_diagonals :
    receipt (1/4) 0 A = receipt (1/4) 0 B ∧ diagonal (1/4) A ≠ diagonal (1/4) B := by
  refine ⟨(same_all 0).1,?_⟩
  intro h
  have e := known_entries _ _ _ h
  rw [three_answers.1,three_answers.2.1] at e
  exact (by decide : ({true} : Finset Bool) ≠ {false}) e

/-- f denotes whichever of the two labels has output share 2/3.
Use true as f here. Swap labels for the other presentation. -/
theorem threshold (x : Input Bool) (h : raw (1/4) x = rawPair) :
    (true ∈ best (1/4) x ↔ x.p true ≤ 2/3) ∧
    (false ∈ best (1/4) x ↔ 2/3 ≤ x.p true) := by
  have t : x.p true + x.p false = 1 := by simpa [Fintype.sum_bool] using x.total
  have p := x.hp
  simp only [best,mem_filter,mem_univ,true_and,Bool.forall_bool,
    recover_order (1/4) 0 x le_rfl,(visible x h).1,(visible x h).2,le_refl,
    and_true,div_le_div_iff₀ (p false) (p true),div_le_div_iff₀ (p true) (p false)]
  constructor <;> constructor <;> intro v <;> linarith

/-- Every prior in this interval can produce the exact same raw pair,
with finite nonnegative penalties. -/
theorem possible (p : ℝ) (lo : 1/4 ≤ p) (hi : p ≤ 3/4) :
    ∃ x : Input Bool, x.p true = p ∧ raw (1/4) x = rawPair := by
  let l := 8*p*(p+1/4)
  let r := 16*(1-p)*(1-p+1/4)
  have hl : 1 ≤ l := by unfold l;nlinarith
  have hr : 1 ≤ r := by unfold r;nlinarith
  let x := pair p l r (by linarith) (by linarith) hl hr
  refine ⟨x,rfl,?_⟩
  have a : 0 < l := by linarith
  have b : 0 < r := by linarith
  funext i
  rw [factor (by norm_num : (0:ℝ) ≤ 1/4)]
  cases i <;> simp only [x,pair,rawPair,Bool.false_eq_true,↓reduceIte,Real.exp_neg,
    Real.exp_log a,Real.exp_log b] <;> field_simp <;> dsimp only [l,r] <;> ring

/-- All three answers remain possible inside every positive radius
around the tie. The equal raw vector fixes the full receipt as well. -/
theorem arbitrarily_close (ε : ℝ) (e : 0 < ε) :
    ∃ x y z : Input Bool,
      (∀ w ∈ [x,y,z], |w.p true - 2/3| < ε ∧ receipt (1/4) 0 w = receipt (1/4) 0 tie) ∧
      best (1/4) x = {true} ∧ best (1/4) y = {false} ∧ best (1/4) z = univ := by
  let s := min (ε/2) (1/12)
  have a : 0 < s := lt_min (by linarith) (by norm_num)
  have b : s < ε := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have c : s ≤ 1/12 := min_le_right _ _
  obtain ⟨x,hx,rx⟩ := possible (2/3-s) (by linarith) (by linarith)
  obtain ⟨y,hy,ry⟩ := possible (2/3+s) (by linarith) (by linarith)
  refine ⟨x,y,tie,?_,?_,?_,three_answers.2.2⟩
  · intro w hw
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
    rcases hw with rfl|rfl|rfl
    · exact ⟨abs_lt.mpr ⟨by linarith,by linarith⟩,receipt_eq _ _ _ _ (rx.trans same_raw.2.2.symm)⟩
    · exact ⟨abs_lt.mpr ⟨by linarith,by linarith⟩,receipt_eq _ _ _ _ (ry.trans same_raw.2.2.symm)⟩
    · simpa [tie,pair] using e
  · ext i
    cases i
    · rw [(threshold x rx).2,mem_singleton];simp;linarith
    · rw [(threshold x rx).1,mem_singleton];simp;linarith
  · ext i
    cases i
    · rw [(threshold y ry).2,mem_singleton];simp;linarith
    · rw [(threshold y ry).1,mem_singleton];simp;linarith

#print axioms entry_order
#print axioms entry_reader
#print axioms known_entries
#print axioms different_diagonals
#print axioms threshold
#print axioms possible
#print axioms arbitrarily_close
end Outcome.Disclosure
