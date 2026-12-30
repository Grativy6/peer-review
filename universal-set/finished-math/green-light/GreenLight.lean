import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.Linarith

/-!
The Department of Finished Mathematics · Local parody
A scalar sequence inspired by Room B's single bright corner. No gauge fields here.
Read the type of the press release, then compare it with the appeal.
-/
open Filter Topology
noncomputable section
namespace GreenLight

def lamp (x : ℝ) : ℝ := if 0 < x then 1 else 0

def FloorOften (f : ℕ → ℝ) : Prop :=
  ∃ d : ℝ, 0 < d ∧ ∃ᶠ n in atTop, d ≤ f n

def corner (n : ℕ) : ℝ := (n : ℝ) / (2 ^ n - 1 : ℝ)

/- Both files pay out in full through the last inspected row.
    The proposition selects the tail classically. This is no decision procedure. -/
open scoped Classical in
def reading (P : Prop) (seen n : ℕ) : ℝ :=
  if n ≤ seen ∨ P then 1 else corner n

theorem prefix_exact (P : Prop) {n seen : ℕ} (h : n ≤ seen) : reading P seen n = 1 :=
  ite_eq_left (Or.inl h)

theorem positive (P : Prop) (seen n : ℕ) : 0 < reading P seen n := by
  unfold reading
  split
  · exact one_pos
  · next h =>
      have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) (lt_of_not_ge (mt Or.inl h))
      exact div_pos (by exact_mod_cast hn) (sub_pos.mpr (one_lt_pow₀ (by norm_num) hn.ne'))

theorem all_green (P : Prop) (seen : ℕ) :
    (fun n => lamp (reading P seen n)) = fun _ => 1 :=
  funext fun n => ite_eq_left (positive P seen n)

-- The press release. Inspect what is converging.
theorem continuum_limits_are_resolved (P : Prop) (seen : ℕ) :
    Tendsto (fun n => lamp (reading P seen n)) atTop (𝓝 1) := by
  rw [all_green]
  exact tendsto_const_nhds

-- The auditor asks for the numbers.
theorem corner_zero : Tendsto corner atTop (𝓝 0) := by
  have top : Tendsto (fun n : ℕ => (n : ℝ) / 2 ^ n) atTop (𝓝 0) := by
    simpa using tendsto_pow_const_div_const_pow_of_one_lt 1 (show (1:ℝ) < 2 by norm_num)
  have tiny : Tendsto (fun n : ℕ => (1:ℝ) / 2 ^ n) atTop (𝓝 0) := by
    simpa using tendsto_pow_const_div_const_pow_of_one_lt 0 (show (1:ℝ) < 2 by norm_num)
  have base := (tendsto_const_nhds (x := (1:ℝ))).sub tiny
  have h := top.div base (by norm_num)
  simp only [zero_div] at h
  apply h.congr'
  filter_upwards with n
  change (n:ℝ) / 2^n / (1 - 1 / 2^n) = (n:ℝ) / (2^n - 1)
  have nz : (2:ℝ)^n ≠ 0 := pow_ne_zero n (by norm_num)
  rw [← div_div_div_cancel_right₀ nz (n : ℝ) ((2:ℝ)^n - 1), sub_div, div_self nz]

theorem numbers_zero {P : Prop} (hp : ¬ P) (seen : ℕ) :
    Tendsto (reading P seen) atTop (𝓝 0) := by
  apply corner_zero.congr'
  filter_upwards [eventually_gt_atTop seen] with n hn
  simp [reading, hp, hn.not_ge]

theorem appeal (P : Prop) (seen : ℕ) : FloorOften (reading P seen) ↔ P := by
  constructor
  · rintro ⟨d, hd, many⟩
    by_contra h
    obtain ⟨_, hle, hlt⟩ := (many.and_eventually ((numbers_zero h seen).eventually
      (gt_mem_nhds hd))).exists
    exact (not_lt_of_ge hle) hlt
  · intro hp
    exact ⟨1, one_pos, (Eventually.of_forall fun n => by simp [reading, hp]).frequently⟩

/-- Give the clerk both the raw prefix and the infinite lamp record. -/
def receipt (P : Prop) (seen : ℕ) : (Fin (seen + 1) → ℝ) × (ℕ → ℝ) :=
  (fun i => reading P seen i.val, fun n => lamp (reading P seen n))

theorem identical (P : Prop) (seen : ℕ) :
    receipt P seen = (fun _ => 1, fun _ => 1) :=
  Prod.ext (funext fun i => prefix_exact P (Nat.le_of_lt_succ i.isLt)) (all_green P seen)

theorem no_reader (seen : ℕ) :
    ¬ ∃ D : ((Fin (seen + 1) → ℝ) × (ℕ → ℝ)) → Prop, ∀ P : Prop,
      D (receipt P seen) ↔ FloorOften (reading P seen) := by
  rintro ⟨D, h⟩
  simp only [identical, appeal] at h
  exact (h False).mp ((h True).mpr trivial)

-- One new bit suffices for this promised family. It need not work for other files.
theorem half_ticket (P : Prop) (seen : ℕ) :
    (1:ℝ) / 2 ≤ reading P seen (seen + 3) ↔ FloorOften (reading P seen) := by
  rw [appeal]
  have bound : ∀ k : ℕ, 2 * ((k + 3 : ℕ) : ℝ) + 1 < (2:ℝ) ^ (k + 3) := by
    intro k
    induction k with
    | zero => norm_num
    | succ k ih =>
      rw [Nat.succ_add, pow_succ]
      push_cast at ih ⊢
      linarith [Nat.cast_nonneg (α := ℝ) k]
  by_cases hp : P
  · simp [reading, hp]
    norm_num
  · simp only [reading, hp, or_false, show ¬ seen + 3 ≤ seen by omega, ite_false,
      iff_false, not_le, corner]
    have h := bound seen
    have h0 := Nat.cast_nonneg (α := ℝ) (seen + 3)
    exact (div_lt_iff₀ (by linarith : 0 < (2:ℝ) ^ (seen + 3) - 1)).mpr (by linarith)

end GreenLight
#print axioms GreenLight.prefix_exact
#print axioms GreenLight.positive
#print axioms GreenLight.all_green
#print axioms GreenLight.continuum_limits_are_resolved
#print axioms GreenLight.corner_zero
#print axioms GreenLight.numbers_zero
#print axioms GreenLight.appeal
#print axioms GreenLight.identical
#print axioms GreenLight.no_reader
#print axioms GreenLight.half_ticket
