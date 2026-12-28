import Bell

namespace BellCards
noncomputable section
open Card

def Supported (w : Law) := ∀ t, t ∉ face → w t = 0

variable {w : Law}

theorem reduce (hw : Supported w) (f : Card → ℝ) :
    ∑ t, w t * f t =
    w U*f U + (w V*f V + (w A*f A + (w B*f B + (w C*f C +
    (w D*f D + (w E*f E + w F*f F)))))) := by
  have eq : ∑ t ∈ face, w t * f t = ∑ t, w t * f t := by
    refine Finset.sum_subset (Finset.subset_univ face) fun t _ ht => ?_
    rw [hw t ht, zero_mul]
  rw [← eq]
  unfold face
  repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]

theorem total (hw : Supported w) :
    ∑ t, w t = w U + (w V + (w A + (w B + (w C + (w D + (w E + w F)))))) := by
  simpa only [mul_one] using reduce hw (fun _ => 1)

theorem entries (h : Valid w) (ok : fits w (1/8)) :
    R w a x = -7/8 ∧ R w b y = -7/8 ∧ R w c z = -7/8 ∧
    R w a y = 3/8 ∧ R w a z = 3/8 ∧ R w b x = 3/8 ∧
    R w b z = 3/8 ∧ R w c x = 3/8 ∧ R w c y = 3/8 := by
  unfold fits at ok
  simp only [abs_le] at ok
  have h1 := sum_bound h
  have h2 := nonneg h
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> linarith

/-- Equality fixes four pair totals even if the one-party means are unknown. -/
theorem pairs (h : Valid w) (ok : fits w (1/8)) :
    w U + w V = 1/16 ∧ w A + w D = 5/16 ∧ w B + w E = 5/16 ∧ w C + w F = 5/16 := by
  have hw : Supported w := support h ok
  have ht := h.mass
  rw [total hw] at ht
  obtain ⟨h1,_,_,h2,h3,_,h4,_,_⟩ := entries h ok
  unfold R at h1 h2 h3 h4
  rw [reduce hw] at h1 h2 h3 h4
  norm_num [s, pair, U,V,A,B,C,D,E,F] at h1 h2 h3 h4 ht ⊢
  refine ⟨?_,?_,?_,?_⟩ <;> linarith

def deck (t : Card) : ℝ :=
  if t ∈ face then if t = U ∨ t = V then 1/32 else 5/32 else 0

theorem deck_supported : Supported deck := by
  intro t ht
  simp [deck, ht]

theorem deck_ok : Valid deck ∧ fair deck ∧ fits deck (1/8) := by
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · intro t
    unfold deck
    split_ifs <;> norm_num
  · rw [total deck_supported]
    norm_num [deck, face, U,V,A,B,C,D,E,F]
  · unfold fair mean
    simp only [reduce deck_supported]
    norm_num [deck, face, s, U,V,A,B,C,D,E,F]
  · unfold fits R
    simp only [reduce deck_supported]
    norm_num [deck, face, pair, s, U,V,A,B,C,D,E,F]

end
end BellCards
