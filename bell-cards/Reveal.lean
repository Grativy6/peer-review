import Deck

namespace BellCards
noncomputable section
open Card
def alice (w : Law) := mean w a = 0 ∧ mean w b = 0 ∧ mean w c = 0

/-- m is Bob's expected sign, not his probability of a plus. -/
def family (m : ℝ) (t : Card) : ℝ :=
  if t ∈ face then deck t + (if t ∈ ({U,A,B,C} : Finset Card) then m/4 else -(m/4))
  else 0

theorem family_zero : family 0 = deck := by
  funext t
  by_cases h : t ∈ face
  · simp [family,h]
  · simp [family,h,deck_supported _ h]

set_option maxHeartbeats 1400000 in
theorem construct (m : ℝ) (hm : |m| ≤ 1/8) :
    Valid (family m) ∧ fits (family m) (1/8) ∧ alice (family m) ∧
    mean (family m) x = m ∧ mean (family m) y = m ∧ mean (family m) z = m := by
  have hf : Supported (family m) := by intro t ht; simp [family, ht]
  rw [abs_le] at hm
  refine ⟨⟨?_,?_⟩,?_,?_,?_,?_,?_⟩
  · intro t
    unfold family deck
    split_ifs <;> linarith
  · rw [total hf]
    norm_num [family,deck,face,U,V,A,B,C,D,E,F]
    ring
  · unfold fits R
    simp only [reduce hf]
    norm_num [family,deck,face,pair,s,U,V,A,B,C,D,E,F,abs_le]
    repeat' first | constructor | linarith
  · unfold alice mean
    simp only [reduce hf]
    norm_num [family,deck,face,s,U,V,A,B,C,D,E,F]
    refine ⟨?_,?_,?_⟩ <;> ring
  all_goals
    unfold mean
    rw [reduce hf]
    norm_num [family,deck,face,s,U,V,A,B,C,D,E,F]
    ring

set_option maxHeartbeats 1000000 in
theorem reconstruct {w : Law} (hw : Valid w) (ok : fits w (1/8)) (ha : alice w) :
    |mean w x| ≤ 1/8 ∧ w = family (mean w x) := by
  let m := mean w x
  have hf : Supported w := support hw ok
  have masses :
      w U = 1/32 + m/4 ∧ w V = 1/32 - m/4 ∧
      w A = 5/32 + m/4 ∧ w B = 5/32 + m/4 ∧ w C = 5/32 + m/4 ∧
      w D = 5/32 - m/4 ∧ w E = 5/32 - m/4 ∧ w F = 5/32 - m/4 := by
    have hp := pairs hw ok
    have hx : mean w x = m := rfl
    unfold alice at ha
    unfold mean at ha hx
    simp only [reduce hf] at ha hx
    norm_num [s,U,V,A,B,C,D,E,F] at ha hx hp ⊢
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> linarith
  rcases masses with ⟨hu,hv,ha',hb,hc,hd,he,hh⟩
  change |m| ≤ 1/8 ∧ w = family m
  constructor
  · rw [abs_le]
    constructor <;> linarith [hw.pos U,hw.pos V]
  · funext t
    by_cases h : t ∈ face
    · simp only [face,Finset.mem_insert,Finset.mem_singleton] at h
      rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
        simp only [hu,hv,ha',hb,hc,hd,he,hh] <;>
        norm_num [family,deck,face,U,V,A,B,C,D,E,F] <;> ring
    · simp [hf _ h, family, h]

theorem read_one {w w' : Law} (h : Valid w) (h' : Valid w')
    (ok : fits w (1/8)) (ok' : fits w' (1/8)) (ha : alice w) (ha' : alice w')
    (same : mean w x = mean w' x) : w = w' :=
  (reconstruct h ok ha).2.trans ((congrArg family same).trans (reconstruct h' ok' ha').2.symm)

end
end BellCards
