import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Module

/-! Separate modern kinematics, in units c = 1. The mass shell is
assumed here, never used as a premise in Ledger.lean. -/
noncomputable section
open scoped RealInnerProductSpace
open Submodule Module
namespace Flashes

/-- Each photon has energy e in the original rest frame. The residual
body has energy E there, momentum -(p+q) and invariant mass m. -/
structure Event (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V] (e E : ℝ) where
  p : V
  q : V
  m : ℝ
  ep : 0 < e
  epos : 0 < E
  mp : 0 < m
  first : ⟪p,p⟫ = e^2
  second : ⟪q,q⟫ = e^2
  shell : m^2 + ⟪p+q,p+q⟫ = E^2

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable {e E : ℝ}

def gamma (b : V) := 1 / Real.sqrt (1 - ‖b‖^2)
def energy (b : V) (u : ℝ) (p : V) := gamma b * (u - ⟪b,p⟫)
def read (b : V) (X : Event V e E) := (energy b e X.p, energy b e X.q)
def body (b : V) (X : Event V e E) := energy b E (-(X.p+X.q))
def loss (X : Event V e E) := E+2*e-X.m

theorem four_momentum (X : Event V e E) :
    -(X.p+X.q)+X.p+X.q = 0 ∧
    E + e + e = E + 2*e ∧
    ⟪X.p,X.p⟫ = e^2 ∧ ⟪X.q,X.q⟫ = e^2 ∧
    X.m^2 + ⟪-(X.p+X.q),-(X.p+X.q)⟫ = E^2 := by
  refine ⟨by abel,by ring,X.first,X.second,?_⟩
  rw [inner_neg_left, inner_neg_right, neg_neg]
  exact X.shell

theorem energy_sum (b : V) (X : Event V e E) :
    body b X + (read b X).1 + (read b X).2 = energy b (E+2*e) 0 := by
  simp only [body,read,energy,inner_neg_right,inner_add_right,inner_zero_right]
  ring

theorem same_energy_iff (b : V) (hb : ‖b‖ < 1) (u : ℝ) (p q : V) :
    energy b u p = energy b u q ↔ ⟪b,p-q⟫ = 0 := by
  have h : 0 < 1-‖b‖^2 := by nlinarith [norm_nonneg b]
  have hg : gamma b ≠ 0 := (one_div_pos.mpr (Real.sqrt_pos.mpr h)).ne'
  rw [energy,energy,mul_right_inj' hg, inner_sub_right,sub_eq_zero,sub_right_inj]

theorem no_recoil_iff (X : Event V e E) :
    loss X = 2*e ↔ X.p+X.q = 0 := by
  have h := X.shell
  unfold loss
  constructor
  · intro hl
    have he : E = X.m := by linarith
    apply (inner_self_eq_zero (𝕜 := ℝ)).mp
    rw [← he] at h
    linarith
  · intro hq
    rw [hq,inner_zero_left] at h
    nlinarith [X.epos,X.mp]

theorem recoil_correction (X : Event V e E) :
    loss X = 2*e + ‖X.p+X.q‖^2 / (E+X.m) := by
  have h := X.shell
  rw [real_inner_self_eq_norm_sq] at h
  have pos : 0 < E+X.m := add_pos X.epos X.mp
  unfold loss
  field_simp
  nlinarith

/-- For equal known e and E the opening-angle dot product is exactly
the information needed to determine the final rest mass. -/
theorem angle_determines (X Y : Event V e E) :
    X.m = Y.m ↔ ⟪X.p,X.q⟫ = ⟪Y.p,Y.q⟫ := by
  have h (W : Event V e E) :
      W.m^2 + 2*e^2 + 2*⟪W.p,W.q⟫ = E^2 := by
    have a := W.shell
    rw [inner_add_left,inner_add_right,inner_add_right,W.first,W.second,
      real_inner_comm W.p W.q] at a
    linarith
  constructor
  · intro he
    have a := h X
    rw [he] at a
    linarith [h Y]
  · intro he; nlinarith [h X, h Y, X.mp,Y.mp]

/-- Each observer gets the two individual energies, even with labels. -/
def Identifies (U : Set V) (e E : ℝ) : Prop :=
  ∀ X Y : Event V e E, (∀ b ∈ U, read b X = read b Y) → X.m = Y.m

theorem from_span (U : Set V) (full : span ℝ U = ⊤) (p q : V)
    (h : ∀ b ∈ U, ⟪b,p-q⟫ = 0) : p = q := by
  have le : span ℝ U ≤ (ℝ ∙ (p-q))ᗮ := by
    apply span_le.mpr
    intro b hb
    exact mem_orthogonal_singleton_iff_inner_left.mpr (h b hb)
  have hh : p-q ∈ span ℝ U := by rw [full]; trivial
  exact sub_eq_zero.mp ((inner_self_eq_zero (𝕜 := ℝ)).mp
    (mem_orthogonal_singleton_iff_inner_left.mp (le hh)))

theorem span_suffices (U : Set V) (valid : ∀ b ∈ U, ‖b‖ < 1)
    (full : span ℝ U = ⊤) : Identifies U e E := by
  intro X Y h
  have hp : X.p = Y.p := from_span U full _ _ fun b hb =>
    (same_energy_iff b (valid b hb) e _ _).mp (congrArg Prod.fst (h b hb))
  have hq : X.q = Y.q := from_span U full _ _ fun b hb =>
    (same_energy_iff b (valid b hb) e _ _).mp (congrArg Prod.snd (h b hb))
  rw [angle_determines,hp,hq]

variable [FiniteDimensional ℝ V]

theorem invisible (U : Set V) (miss : span ℝ U ≠ ⊤) :
    ∃ w : V, ‖w‖ = 1 ∧ ∀ b ∈ U, ⟪b,w⟫ = 0 := by
  have h : (span ℝ U)ᗮ ≠ ⊥ := mt orthogonal_eq_bot_iff.mp miss
  obtain ⟨w,hw,hn⟩ := exists_mem_ne_zero_of_ne_bot h
  refine ⟨‖w‖⁻¹ • w, ?_, ?_⟩
  · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity),inv_mul_cancel₀ (norm_ne_zero_iff.mpr hn)]
  · intro b hb
    rw [real_inner_smul_right, inner_right_of_mem_orthogonal (subset_span hb) hw,mul_zero]

theorem room_for_rays (dim : 2 ≤ finrank ℝ V) (w : V) (hw : ‖w‖ = 1) :
    ∃ u : V, ‖u‖ = 1 ∧ ⟪w,u⟫ = 0 := by
  have hn : w ≠ 0 := by intro e; rw [e,norm_zero] at hw; norm_num at hw
  have h : span ℝ ({w} : Set V) ≠ ⊤ := by
    intro eq
    have hr := finrank_span_singleton (K := ℝ) hn
    rw [eq,finrank_top] at hr
    omega
  obtain ⟨u,hu,hwu⟩ := invisible _ h
  exact ⟨u,hu,hwu w (by simp)⟩

#print axioms four_momentum
#print axioms energy_sum
#print axioms same_energy_iff
#print axioms no_recoil_iff
#print axioms recoil_correction
#print axioms angle_determines
#print axioms invisible
#print axioms from_span
#print axioms span_suffices
#print axioms room_for_rays
end Flashes
