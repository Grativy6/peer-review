import Reveal

/- Equal-weight realization of an Alice-balanced optimal law.
   n = 16r, and Bob's plus count at setting x is 7r + 2j with 0 ≤ j ≤ r. -/
namespace BellCards
noncomputable section
open Card

structure Pack (n : ℕ) (w : Law) (k : Card → ℕ) : Prop where
  positive : 0 < n
  valid : Valid w
  balanced : alice w
  optimal : fits w (1/8)
  total : ∑ t, k t = n
  counts : ∀ t, (k t : ℝ) = n * w t

def plus (n : ℕ) (w : Law) : ℝ := n * ((1 + mean w x)/2)

theorem necessary {n : ℕ} {w : Law} {k : Card → ℕ} (h : Pack n w k) :
    ∃ r : ℕ, n = 16*r ∧ k U ≤ r ∧ plus n w = 7*r + 2*(k U:ℝ) := by
  have m := (pairs h.valid h.optimal).1
  have hv := h.counts V
  have hu := h.counts U
  have ne : (n:ℝ) = 16*((k U:ℝ) + k V) := by
    nlinarith [congrArg (fun z : ℝ => (n:ℝ)*z) m]
  have hn : n = 16*(k U+k V) := by exact_mod_cast ne
  refine ⟨k U + k V, hn, Nat.le_add_right _ _, ?_⟩
  have hU : w U = 1/32 + mean w x / 4 := by
    exact (congrFun (reconstruct h.valid h.optimal h.balanced).2 U).trans
      (by norm_num [family,deck,face])
  unfold plus
  rw [hU] at hu
  push_cast
  linarith

def copies (r j : ℕ) (t : Card) : ℕ :=
  if t ∉ face then 0 else if t = U then j else if t = V then r-j
  else if t ∈ ({A,B,C} : Finset Card) then 2*r+j else 3*r-j

set_option maxHeartbeats 900000 in
theorem sufficient (r j : ℕ) (hr : 0 < r) (hj : j ≤ r) :
    ∃ w, Pack (16*r) w (copies r j) ∧ plus (16*r) w = 7*(r:ℝ) + 2*(j:ℝ) := by
  let m : ℝ := (2*(j:ℝ) - r) / (8*r)
  have hr' : (0:ℝ) < r := by exact_mod_cast hr
  have hj' : (j:ℝ) ≤ r := by exact_mod_cast hj
  have hm : |m| ≤ 1/8 := by
    unfold m
    rw [abs_le, le_div_iff₀ (by positivity), div_le_iff₀ (by positivity)]
    constructor <;> linarith [Nat.cast_nonneg (α:=ℝ) j]
  obtain ⟨valid, ok, bal, mx, _, _⟩ := construct m hm
  have scale : (r:ℝ) * m = (2*(j:ℝ)-r)/8 := by unfold m; field_simp
  have count (t : Card) : (copies r j t : ℝ) = ((16*r:ℕ):ℝ) * family m t := by
    by_cases ht : t ∈ face
    · simp only [face,Finset.mem_insert,Finset.mem_singleton] at ht
      have hj3 : j ≤ 3*r := by omega
      rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
        norm_num [copies, family, deck, face, U,V,A,B,C,D,E,F,
          Nat.cast_sub hj, Nat.cast_sub hj3] <;> linarith
    · simp [copies, family, ht]
  refine ⟨family m, ⟨by omega,valid,bal,ok,?_,count⟩,?_⟩
  · have sum : ∑ t, (copies r j t:ℝ) = ((16*r:ℕ):ℝ) := by
      simp only [count, ← Finset.mul_sum, valid.mass, mul_one]
    exact_mod_cast sum
  · unfold plus
    rw [mx]
    push_cast
    linarith

end
end BellCards
