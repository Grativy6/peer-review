import WilsonMovement

/-!
For an arbitrary coupling with the same stationary path marginals
and an unchanged anchor, the two independent arms give an upper
bound up to a factor two. This needs no velocity assumption.
-/
open MeasureTheory ProbabilityTheory Filter YM.Blocking YM.OperatorForm YM.PhysicalTime
  YM.Wilson YM.Wilson.TorusProbe YM.Marginal YM.Flux YM.Variational135
  Refresh TurnBack
open scoped ProbabilityTheory InnerProductSpace ComplexOrder Topology
noncomputable section
namespace LongClock
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 490000
local notation "μ₂" => suHaar 2
local notation "π₂" => defining 2
local notation "hπ₂" => MatrixFamily.rep_continuous (definingFamily 2)

section Projection
variable {X Y Z : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X]
    [NormedAddCommGroup Y] [InnerProductSpace ℂ Y]
    [NormedAddCommGroup Z] [InnerProductSpace ℂ Z]

theorem cross (J F : X →ₗᵢ[ℂ] Y) (P : X →L[ℂ] X)
    (equal : ∀ x, inner ℂ (J x) (F x) = inner ℂ x (P x)) (x y : X) :
    inner ℂ (J x) (F y) = inner ℂ x (P y) := by
  have s (z) : inner ℂ (J x) (F z) + inner ℂ (J z) (F x) =
      inner ℂ x (P z) + inner ℂ z (P x) := by
    have h := equal (x+z)
    simp only [map_add,inner_add_left,inner_add_right,equal] at h
    linear_combination h
  have i := s (Complex.I • y)
  simp only [map_smul,inner_smul_left,inner_smul_right,Complex.conj_I] at i
  apply mul_left_cancel₀ (show (2:ℂ)*Complex.I ≠ 0 by exact mul_ne_zero (by norm_num) Complex.I_ne_zero)
  linear_combination Complex.I * s y + i

theorem residual (J F : X →ₗᵢ[ℂ] Y) (P : X →L[ℂ] X)
    (equal : ∀ x, inner ℂ (J x) (F x) = inner ℂ x (P x)) (v : X) :
    ‖J (P v) - F v‖^2 = ‖v‖^2 - ‖P v‖^2 := by
  rw [norm_sub_sq (𝕜:=ℂ),J.norm_map,F.norm_map,cross J F P equal]
  change ‖P v‖^2-2*(inner ℂ (P v) (P v)).re+‖v‖^2 = _
  rw [← show ‖P v‖^2=(inner ℂ (P v) (P v)).re from norm_sq_eq_re_inner (𝕜:=ℂ) _]
  ring

theorem pinned (J F : X →ₗᵢ[ℂ] Y) (P : X →L[ℂ] X)
    (equal : ∀ x, inner ℂ (J x) (F x) = inner ℂ x (P x))
    (a b : Y →ₗᵢ[ℂ] Z) (pin : ∀ x, a (J x) = b (J x)) (v : X) :
    ‖a (F v)-b (F v)‖^2 ≤ 4*(‖v‖^2 - ‖P v‖^2) := by
  have h := norm_sub_le_norm_sub_add_norm_sub (a (F v)) (a (J (P v))) (b (F v))
  rw [norm_sub_rev (a (F v)) (a (J (P v))),← map_sub,a.norm_map,pin,← map_sub,b.norm_map] at h
  apply (pow_le_pow_left₀ (norm_nonneg _) h 2).trans
  rw [← residual J F P equal]
  right
  ring
end Projection

variable {N : ℕ} [NeZero N] {β : ℝ} {off : Bool}
local notation "ν" => productHaar (TorusEdges N) μ₂
local notation "K" => slabKernel π₂ hπ₂ β (torusPotential π₂ hπ₂ N β off)
local notation "R" => kernelOperator ν K
local notation "H" => torusSector μ₂ N
variable (d : Slice μ₂ π₂ hπ₂ β off N)
local notation "ρ" => groundLaw ν d.Ω
local notation "p" => groundTransition ν K d.Ω ‖R‖
local notation "U" => groundUnitary ν d.Ω d.pos

def pathLaw :=
  letI : IsMarkovKernel p := (row_facts μ₂ π₂ hπ₂ β off N d).2.1
  twoSided ρ (strictFuture p)

def atSite (n : ℤ) : H →ₗᵢ[ℂ] Lp ℂ 2 (pathLaw d) :=
  letI : IsProbabilityMeasure ρ := groundLaw_probability ν d.Ω d.unit
  letI : IsMarkovKernel p := (row_facts μ₂ π₂ hπ₂ β off N d).2.1
  let j := pathObservation ρ p (row_facts μ₂ π₂ hπ₂ β off N d).2.2 n
  j.comp ((U).symm.toLinearIsometry.comp (H).subtypeₗᵢ)

theorem pinned_wilson {Z : Type*} [NormedAddCommGroup Z] [InnerProductSpace ℂ Z]
    {T : H →L[ℂ] H} (step : IsWilsonStep μ₂ π₂ hπ₂ N β off T)
    (a b : Lp ℂ 2 (pathLaw d) →ₗᵢ[ℂ] Z)
    (pin : ∀ v, a (atSite d 0 v) = b (atSite d 0 v)) (v : H) (n : ℕ) :
    ‖a (atSite d n v) - b (atSite d n v)‖^2 ≤ 2 * arms d v n := by
  rw [arms_energy d step,← mul_assoc,show (2:ℝ)*2=4 by norm_num]
  exact pinned _ _ (T^n) (fun x => reading d step x n) a b pin v

theorem small_window [CompleteSpace (torusSector (suHaar 2) N)] {a : ℝ}
    (ha : 0 < a) {T : H →L[ℂ] H} (step : IsWilsonStep μ₂ π₂ hπ₂ N β off T)
    (phys : ∃ ω : H, ∃ M : H →ₗ.[ℂ] H, VacuumHamiltonian T a ω M)
    (v : H) (n : ℕ) :
    arms d (hot T a v) n ≤ 4*((n:ℝ)*a)*returnAt T v (k a) := by
  have l := returns T (hot T a v) ha phys
  have whole := phys
  obtain ⟨ω,M,sa,nn,_,_,eq,_⟩ := whole
  have sym : ∀ x y, inner ℂ (T x) y = inner ℂ x (T y) := by
    rw [← eq]
    exact (ShortTime.heat_law M sa nn).sym _ ha.le
  have b := run l 0 (2*n)
  rw [Nat.zero_add,twice _ _ sym,loss,zero_add,show returnAt T (hot T a v) 0 =
      ‖hot T a v‖^2 by
        rw [returnAt,pow_zero,one_apply_eq_self]
        exact (norm_sq_eq_re_inner (𝕜:=ℂ) _).symm,
      show returnAt T (hot T a v) 1 = ret T a v by rw [returnAt,pow_one];rfl] at b
  rw [arms_energy d step]
  push_cast at b
  have c := mul_le_mul_of_nonneg_left (late_loss T v ha phys) (Nat.cast_nonneg (α:=ℝ) n)
  linarith only [b,c]

#print axioms small_window
#print axioms cross
#print axioms residual
#print axioms pinned
#print axioms pinned_wilson
end LongClock

