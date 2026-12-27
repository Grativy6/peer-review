import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Follow-up after discussion of the branch merger. Only real scalar
algebra and a fixed load. No assertion that a discrete function solves an ODE. -/
open Filter Topology
noncomputable section
namespace AtTheFold

def F (a k A c : ℝ) := a*c*(1-c/k)-A
def G (a k A c : ℝ) := a*c*(k-c)-A

theorem catalog_center (a k A c : ℝ) (hk : k ≠ 0) :
    F a k A c = a*k/4 - A - (a/k)*(c-k/2)^2 := by
  unfold F
  field_simp
  ring

theorem helper_center (a k A c : ℝ) :
    G a k A c = a*k^2/4 - A - a*(c-k/2)^2 := by
  unfold G
  ring

theorem merge_versus_none (c : ℝ) :
    G 1 2 1 c = -(c-1)^2 ∧ F 1 2 1 c = -((c-1)^2+1)/2 ∧ F 1 2 1 c < 0 := by
  have e : F 1 2 1 c = -((c-1)^2+1)/2 := by unfold F; ring
  exact ⟨by unfold G; ring, e, by linarith [sq_nonneg (c-1)]⟩

/-- Displacement from the double root, only up to a possible first pole. -/
def shift (q u t : ℝ) := u / (1 + q*u*t)

theorem starts (q u : ℝ) : shift q u 0 = u := by simp [shift]

theorem solves (q u t : ℝ) (h : 1 + q*u*t ≠ 0) :
    HasDerivAt (shift q u) (-q*(shift q u t)^2) t := by
  have hd : HasDerivAt (fun s : ℝ => 1 + q*u*s) (q*u) t := by
    simpa using (((hasDerivAt_id' t).const_mul (q*u)).const_add (1:ℝ))
  have e := (hasDerivAt_const t u).div hd h
  change HasDerivAt (shift q u) ((0 * (1 + q*u*t) - u * (q*u)) / (1 + q*u*t)^2) t at e
  rw [show -q*(shift q u t)^2 = (0 * (1 + q*u*t) - u * (q*u)) / (1 + q*u*t)^2 by
    unfold shift; rw [div_pow]; ring]
  exact e

theorem upper_side {q u : ℝ} (hq : 0 < q) (hu : 0 < u) :
    (∀ t : ℝ, 0 ≤ t → 0 < shift q u t ∧ shift q u t ≤ u) ∧
    Tendsto (shift q u) atTop (𝓝 0) := by
  have hqu := mul_pos hq hu
  constructor
  · intro t ht
    have h := mul_nonneg hqu.le ht
    have hp : 0 < 1 + q*u*t := by linarith
    exact ⟨div_pos hu hp, (div_le_iff₀ hp).mpr (by nlinarith [mul_nonneg hu.le h])⟩
  · have he : Tendsto (fun t : ℝ => q*u*t) atTop atTop := tendsto_id.const_mul_atTop hqu
    have hden : Tendsto (fun t : ℝ => 1+q*u*t) atTop atTop :=
      tendsto_atTop_mono (fun _ => le_add_of_nonneg_left zero_le_one) he
    exact tendsto_const_nhds.div_atTop hden

/-- Starting below the positive double root b, the explicit trajectory
    b + shift reaches zero at a positive time before a pole. -/
theorem lower_side {q b u : ℝ} (hq : 0 < q) (hb : 0 < b) (hu : u < 0)
    (hstart : 0 < b+u) :
    ∃ T : ℝ, 0 < T ∧ (∀ t : ℝ, 0 ≤ t → t ≤ T → 0 < 1+q*u*t) ∧
      b + shift q u T = 0 := by
  let T := (b+u)/(-(q*u)*b)
  have hn : q*u < 0 := mul_neg_of_pos_of_neg hq hu
  have hc : 0 < -(q*u)*b := mul_pos (neg_pos.mpr hn) hb
  have hd : 1+q*u*T = -u/b := by
    unfold T
    have hq' := hq.ne'
    have hu' := hu.ne
    have hb' := hb.ne'
    field_simp
    ring
  refine ⟨T, div_pos hstart hc, ?_, ?_⟩
  · intro t _ ht
    have hT := div_pos (neg_pos.mpr hu) hb
    linarith [mul_le_mul_of_nonpos_left ht hn.le]
  · unfold shift
    rw [hd]
    have hu' := hu.ne
    have hb' := hb.ne'
    field_simp
    ring

#print axioms catalog_center
#print axioms helper_center
#print axioms merge_versus_none
#print axioms starts
#print axioms solves
#print axioms upper_side
#print axioms lower_side
end AtTheFold
