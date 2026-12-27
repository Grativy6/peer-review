import RedQueen

/-! RED-QUEEN-001. Candidate contracts to test, not an assertion of the
author's intent. Real capacity is nonzero for the algebraic identities.
The executable interface admits positive integer capacity only. -/
open Monolithic102
namespace RedQueen

noncomputable def helperGain (a k : ℝ) := a / k

/-- Real extension, with argument order matching the integer helper. -/
noncomputable def extended (h c k b d g r : ℝ) := h*c*(k-c) - b*d + g*r

theorem gain_correct (a c k b d g r : ℝ) (hk : k ≠ 0) :
    extended (helperGain a k) c k b d g r = source a c k b d g r := by
  unfold extended helperGain source
  field_simp

/-- The two endpoints carry no information about gain calibration. -/
theorem pointwise_iff (a h c k b d g r : ℝ) (hk : k ≠ 0) :
    extended h c k b d g r = source a c k b d g r ↔
      h = helperGain a k ∨ c = 0 ∨ c = k := by
  rw [← gain_correct _ _ _ _ _ _ _ hk]
  have factor : extended h c k b d g r - extended (helperGain a k) c k b d g r =
      (h - helperGain a k) * (c * (c-k)) * (-1) := by unfold extended; ring
  rw [← sub_eq_zero, factor]
  simp [mul_eq_zero,sub_eq_zero]

theorem same_parameters_iff (a c k b d g r : ℝ) (hk : k ≠ 0) :
    extended a c k b d g r = source a c k b d g r ↔
      a = 0 ∨ k = 1 ∨ c = 0 ∨ c = k := by
  have h : a = helperGain a k ↔ a = 0 ∨ k = 1 := by
    unfold helperGain
    rw [eq_div_iff hk, ← sub_eq_zero, show a*k-a = a*(k-1) by ring,
      mul_eq_zero,sub_eq_zero]
  rw [pointwise_iff _ _ _ _ _ _ _ _ hk, h, or_assoc]

theorem universal_iff (a h k b d g r : ℝ) (hk : k ≠ 0) :
    (∀ c : ℝ, extended h c k b d g r = source a c k b d g r) ↔
      h = helperGain a k := by
  constructor
  · intro all
    rcases (pointwise_iff a h (k/2) k b d g r hk).mp (all (k/2)) with e|e|e
    · exact e
    · exact (hk (by linarith)).elim
    · exact (hk (by linarith)).elim
  · rintro rfl c
    exact gain_correct _ _ _ _ _ _ _ hk

/-- Offer an integer gain only if the exact coefficient is representable. -/
def checkedGain (a k : ℤ) : Option ℤ :=
  if 0 < k ∧ k ∣ a then some (a/k) else none

theorem exact_gain_iff (a k h : ℤ) :
    checkedGain a k = some h ↔ 0 < k ∧ a = k*h := by
  unfold checkedGain
  split
  · rename_i ok
    obtain ⟨pos,w,rfl⟩ := ok
    rw [Int.mul_ediv_cancel_left w pos.ne']
    simp [pos,pos.ne']
  · rename_i bad
    constructor
    · simp
    · rintro ⟨pos,e⟩
      exact (bad ⟨pos,h,e⟩).elim

theorem accepts_gain (a h c k b d g r : ℤ) (ok : checkedGain a k = some h) :
    (ME062.redQueenRhs h c k b d g r : ℝ) = source a c k b d g r := by
  obtain ⟨pos,rfl⟩ := (exact_gain_iff _ _ _).mp ok
  have hk : (k:ℝ) ≠ 0 := by exact_mod_cast pos.ne'
  rw [parameter_reading _ _ _ _ _ _ _ hk,Int.cast_mul,mul_comm (k:ℝ)]

/-- Numerator for the canonical rate with denominator K, using the upstream helper. -/
def scaled (a c k b d g r : ℤ) :=
  ME062.redQueenRhs a c k (k*b) d (k*g) r

def checkedRate (a c k b d g r : ℤ) : Option (ℤ × ℤ) :=
  if 0 < k then some (scaled a c k b d g r, k) else none

theorem exact_rate (a c k b d g r n den : ℤ)
    (ok : checkedRate a c k b d g r = some (n,den)) :
    0 < den ∧ (n : ℝ) / den = source a c k b d g r := by
  unfold checkedRate at ok
  split at ok
  · rename_i pos
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj ok)
    have hk : (k:ℝ) ≠ 0 := by exact_mod_cast pos.ne'
    exact ⟨pos, by rw [scaled, numerator_reading _ _ _ _ _ _ _ hk,
      mul_div_cancel_left₀ _ hk]⟩
  · contradiction

theorem zero_iff (a c k b d g r : ℤ) (hk : 0 < k) :
    ME063.equilibrium (scaled a c k b d g r) ↔ source a c k b d g r = 0 := by
  have e := exact_rate a c k b d g r _ _ (if_pos hk)
  rw [← e.2,div_eq_zero_iff]
  have h : (k:ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  simp [ME063.equilibrium,h]

theorem sign_iff (a c k b d g r : ℤ) (hk : 0 < k) :
    0 < scaled a c k b d g r ↔ 0 < source a c k b d g r := by
  have e := exact_rate a c k b d g r _ _ (if_pos hk)
  have h : (0:ℝ) < k := by exact_mod_cast hk
  rw [← e.2, lt_div_iff₀ h,zero_mul]
  exact_mod_cast Iff.rfl

theorem capacity_family (k : ℤ) (hk : 2 ≤ k) :
    ME063.equilibrium (ME062.redQueenRhs 1 1 k 1 (k-1) 1 0) ∧
    (∀ c : ℝ, source 1 c k 1 ((k:ℝ)-1) 1 0 < 0) ∧
    ¬ ME063.equilibrium (scaled 1 1 k 1 (k-1) 1 0) := by
  have h : (2:ℝ) ≤ k := by exact_mod_cast hk
  refine ⟨stationary_helper k,fun c => strict_decline k c h,?_⟩
  rw [zero_iff _ _ _ _ _ _ _ (by omega)]
  push_cast
  exact (strict_decline k 1 h).ne

theorem tiny_cases :
    checkedGain 1 2 = none ∧ checkedGain 2 2 = some 1 ∧
    checkedRate 1 1 2 1 1 1 0 = some (-1,2) ∧
    checkedRate 2 1 2 1 1 1 0 = some (0,2) ∧
    checkedRate 1 1 0 1 1 1 0 = none ∧ checkedGain 2 (-2) = none := by
  decide

#print axioms gain_correct
#print axioms pointwise_iff
#print axioms same_parameters_iff
#print axioms universal_iff
#print axioms exact_gain_iff
#print axioms accepts_gain
#print axioms exact_rate
#print axioms zero_iff
#print axioms sign_iff
#print axioms capacity_family
#print axioms tiny_cases
end RedQueen
