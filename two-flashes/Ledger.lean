import Mathlib.Analysis.Real.Sqrt
import Mathlib.Topology.Algebra.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
Einstein, Annalen der Physik (1905), pp. 639–641. The frame balances,
light transformation, and low-speed calibration are inputs, not conclusions.
b is v/c. M represents inertial mass multiplied by c² in energy units.
No mass-shell identity is used in this module.
-/
noncomputable section
open Filter Topology
namespace Ledger

def boost (b : ℝ) := 1 / Real.sqrt (1 - b^2)
def flash (b L u : ℝ) := boost b * (L/2) * (1-b*u)

theorem boosted_sum (b L u : ℝ) :
    flash b L u + flash b L (-u) = L*boost b := by
  unfold flash; ring

/-- C₀ and C₁ are allowed to differ here to expose the assumption. -/
theorem balance (b L u E₀ E₁ H₀ H₁ K₀ K₁ C₀ C₁ : ℝ)
    (rest : E₀ = E₁ + L)
    (moving : H₀ = H₁ + (flash b L u + flash b L (-u)))
    (before : H₀-E₀ = K₀+C₀) (after : H₁-E₁ = K₁+C₁) :
    K₀-K₁ + (C₀-C₁) = L * (boost b - 1) := by
  rw [boosted_sum] at moving
  linarith

/-- Diagnostic for a transcription with two internal plus signs. -/
theorem subtraction_error (E₀ E₁ H₀ H₁ L g : ℝ)
    (rest : E₀ = E₁ + L) (moving : H₀ = H₁ + L*g) :
    (H₀+E₀)-(H₁+E₁) - L*(g-1) = 2*L ∧
    (H₀-E₀)-(H₁-E₁) = L*(g-1) := by
  constructor <;> linarith

def normalized (b y : ℝ) := 2*y/b^2

theorem rationalize (b : ℝ) (hn : b ≠ 0) (hv : b^2 < 1) :
    normalized b (boost b - 1) =
      2 / (Real.sqrt (1-b^2) * (1 + Real.sqrt (1-b^2))) := by
  have hp : 0 < Real.sqrt (1-b^2) := Real.sqrt_pos.mpr (by linarith)
  have hx : 0 < 1 + Real.sqrt (1-b^2) := by linarith
  have hs := Real.sq_sqrt (show 0 ≤ 1-b^2 by linarith)
  unfold normalized boost
  field_simp
  nlinarith

/-- Exact leading coefficient along any nonzero subluminal sequence
converging to zero. No truncation of an equality at a single speed. -/
theorem low_speed (b : ℕ → ℝ) (hn : ∀ n, b n ≠ 0) (hv : ∀ n, (b n)^2 < 1)
    (h : Tendsto b atTop (𝓝 0)) :
    Tendsto (fun n => normalized (b n) (boost (b n)-1)) atTop (𝓝 1) := by
  have hs : Tendsto (fun n => Real.sqrt (1-(b n)^2)) atTop (𝓝 1) := by
    simpa using ((tendsto_const_nhds (x := (1:ℝ))).sub (h.pow 2)).sqrt
  have hd := hs.mul ((tendsto_const_nhds (x := (1:ℝ))).add hs)
  have hr := (tendsto_const_nhds (x := (2:ℝ))).div hd (by norm_num)
  norm_num at hr
  simp_rw [fun n => rationalize (b n) (hn n) (hv n)]
  exact hr

structure Episode (L : ℝ) where
  b : ℕ → ℝ
  nonzero : ∀ n, b n ≠ 0
  admissible : ∀ n, (b n)^2 < 1
  slow : Tendsto b atTop (𝓝 0)
  K₀ : ℕ → ℝ
  K₁ : ℕ → ℝ
  C₀ : ℕ → ℝ
  C₁ : ℕ → ℝ
  book : ∀ n, K₀ n - K₁ n + (C₀ n - C₁ n) = L * (boost (b n) - 1)

def Calibrated (b K : ℕ → ℝ) (M : ℝ) :=
  Tendsto (fun n => normalized (b n) (K n)) atTop (𝓝 M)

variable {L M₀ M₁ : ℝ} (s : Episode L)

/-- The scaled offset drift has a forced limit once the kinetic
coefficients exist. This is an accounting identity, not a new force. -/
theorem offset_price (h₀ : Calibrated s.b s.K₀ M₀) (h₁ : Calibrated s.b s.K₁ M₁) :
    Tendsto (fun n => normalized (s.b n) (s.C₀ n - s.C₁ n)) atTop
      (𝓝 (L - (M₀-M₁))) := by
  have hv := (low_speed s.b s.nonzero s.admissible s.slow).const_mul L
  rw [mul_one] at hv
  have h := hv.sub (h₀.sub h₁)
  apply h.congr'
  refine Eventually.of_forall fun n => ?_
  have eq := sub_eq_of_eq_add' (s.book n).symm
  dsimp
  rw [← eq]
  unfold normalized
  ring

theorem calibration_iff (h₀ : Calibrated s.b s.K₀ M₀) (h₁ : Calibrated s.b s.K₁ M₁) :
    M₀ - M₁ = L ↔
      Tendsto (fun n => normalized (s.b n) (s.C₀ n - s.C₁ n)) atTop (𝓝 0) := by
  have h := offset_price s h₀ h₁
  constructor
  · intro e; rwa [e,sub_self] at h
  · intro e; linarith [tendsto_nhds_unique h e]

theorem mass_change (h₀ : Calibrated s.b s.K₀ M₀) (h₁ : Calibrated s.b s.K₁ M₁)
    (same : ∀ n, s.C₀ n = s.C₁ n) : M₀ - M₁ = L := by
  apply (calibration_iff s h₀ h₁).mpr
  simp [same,normalized]

theorem zero_speed_control (L u : ℝ) :
    flash 0 L u + flash 0 L (-u) = L ∧
    (L+L) - L*(boost 0-1) = 2*L := by
  rw [boosted_sum]
  simp [boost,two_mul]

#print axioms boosted_sum
#print axioms balance
#print axioms subtraction_error
#print axioms rationalize
#print axioms low_speed
#print axioms offset_price
#print axioms calibration_iff
#print axioms mass_change
#print axioms zero_speed_control
end Ledger
