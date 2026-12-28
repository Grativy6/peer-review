import Rigidity

namespace BellCards
noncomputable section
open Card

variable {w : Law}

/- At the optimum, the nine products alone pin down the complementary
pair totals. The six single-site means pin down the individual signs. -/
set_option maxHeartbeats 900000 in
theorem unique_fair (h : Valid w) (ok : fits w (1/8)) (f : fair w) : w = deck := by
  have hw : Supported w := support h ok
  have weights : w U = 1/32 ∧ w V = 1/32 ∧ w A = 5/32 ∧ w B = 5/32 ∧
      w C = 5/32 ∧ w D = 5/32 ∧ w E = 5/32 ∧ w F = 5/32 := by
    have hp := pairs h ok
    unfold fair mean at f
    simp only [reduce hw] at f
    norm_num [s, U,V,A,B,C,D,E,F] at f hp ⊢
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> linarith
  funext t
  by_cases ht : t ∈ face
  · simp only [face, Finset.mem_insert, Finset.mem_singleton] at ht
    rcases weights with ⟨hu,hv,ha,hb,hc,hd,he,hf⟩
    rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      simp only [hu,hv,ha,hb,hc,hd,he,hf] <;> norm_num [deck, face, U,V,A,B,C,D,E,F]
  · exact (hw _ ht).trans (deck_supported _ ht).symm

/-- An unequal split of every sign pair. -/
def tilted (t : Card) : ℝ := if t = U then 1/16 else if t ∈ ({A,B,C} : Finset Card)
  then 5/16 else 0

theorem tilted_ok : Valid tilted ∧ fits tilted (1/8) ∧ ¬fair tilted := by
  have supp : Supported tilted := by
    intro t h
    simp only [face,Finset.mem_insert,Finset.mem_singleton,not_or] at h
    simp [tilted, h.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1]
  refine ⟨⟨?_,?_⟩,?_,?_⟩
  · intro t
    unfold tilted
    split_ifs <;> norm_num
  · rw [total supp]
    norm_num [tilted,U,V,A,B,C,D,E,F]
  · unfold fits R
    simp only [reduce supp]
    norm_num [tilted, pair, s, U,V,A,B,C,D,E,F]
  · intro f
    have h := f.1
    unfold mean at h
    rw [reduce supp] at h
    norm_num [tilted, s, U,V,A,B,C,D,E,F] at h

/-- A count function realizes the fair optimum using n equally likely cards. -/
def Realizable (n : ℕ) : Prop :=
  0 < n ∧ ∃ (w : Law) (k : Card → ℕ), Valid w ∧ fair w ∧ fits w (1/8) ∧
    (∑ t, k t) = n ∧ ∀ t, (k t : ℝ) = n * w t

theorem deck_size (n : ℕ) (hn : 0 < n) : Realizable n ↔ 32 ∣ n := by
  constructor
  · rintro ⟨_, w, k, h, f, ok, _, data⟩
    have eq := data U
    rw [unique_fair h ok f, show deck U = 1/32 by norm_num [deck,face]] at eq
    refine ⟨k U, ?_⟩
    have num : (n:ℝ) = 32 * (k U:ℝ) := by linarith
    exact_mod_cast num
  · rintro ⟨m, hm⟩
    let k : Card → ℕ := fun t => if t ∈ face then if t = U ∨ t = V then m else 5*m else 0
    have eq (t : Card) : (k t : ℝ) = n * deck t := by
      rw [hm]
      dsimp only [k, deck]
      split_ifs <;> push_cast <;> ring
    refine ⟨hn, deck, k, deck_ok.1, deck_ok.2.1, deck_ok.2.2, ?_, eq⟩
    have num : (∑ t, (k t : ℝ)) = (n:ℝ) := by
      simp only [eq, ← Finset.mul_sum, deck_ok.1.mass, mul_one]
    exact_mod_cast num

end
end BellCards
