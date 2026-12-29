import TwoClocks
import I34Wilson
import StationaryPair
/-!
An actual reference move. Use the two sides of the stationary
path from the release, with a common time-zero slice. No claim
that this is a cheap auxiliary Hamiltonian update.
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

variable {N : ℕ} [NeZero N] {β : ℝ} {off : Bool}
local notation "ν" => productHaar (TorusEdges N) μ₂
local notation "K" => slabKernel π₂ hπ₂ β (torusPotential π₂ hπ₂ N β off)
local notation "A" => kernelOperator ν K
local notation "H" => torusSector μ₂ N
variable (d : Slice μ₂ π₂ hπ₂ β off N)
local notation "ρ" => groundLaw ν d.Ω
local notation "p" => groundTransition ν K d.Ω ‖A‖
local notation "U" => groundUnitary ν d.Ω d.pos

def arms (v : H) (n : ℕ) : ℝ :=
  letI : IsProbabilityMeasure ρ := groundLaw_probability ν d.Ω d.unit
  letI : IsMarkovKernel p := (row_facts μ₂ π₂ hπ₂ β off N d).2.1
  let J := pathObservation ρ p (row_facts μ₂ π₂ hπ₂ β off N d).2.2
  ‖J (-(n:ℤ)) ((U).symm v.val) - J n ((U).symm v.val)‖^2

theorem arms_energy {T : H →L[ℂ] H} (step : IsWilsonStep μ₂ π₂ hπ₂ N β off T)
    (v : H) (n : ℕ) :
    arms d v n = 2*(‖v‖^2 - ‖(T^n) v‖^2) := by
  let : IsProbabilityMeasure ρ := groundLaw_probability ν d.Ω d.unit
  let : IsMarkovKernel p := (row_facts μ₂ π₂ hπ₂ β off N d).2.1
  have bal := (row_facts μ₂ π₂ hπ₂ β off N d).2.2
  have stat := YM.Coercivity.Reversible.stationary ρ p bal
  let F := (U).symm v.val
  let P := groundConjugate U (normalizedSlab A)
  let J := pathObservation ρ p bal
  have identity := path_observation_pair ρ p bal stat P
    (ground_operator_action ν d.Ω d.pos K (slab_kernel_pos π₂ hπ₂ β _)) n n F
  have chain (m : ℕ) : U ((P^m) F) = ((T^m) v).val := by
    induction m with
    | zero => simp [F]
    | succ m ih =>
      rw [pow_succ' P m,pow_succ' T m,mul_apply_eq_comp,mul_apply_eq_comp]
      unfold P at *
      rw [groundConjugate_intertwine,ih]
      obtain ⟨red,rfl⟩ := step
      rfl
  have e : ‖(P^n) F‖ = ‖(T^n) v‖ := by rw [← (U).norm_map,chain];rfl
  have f : ‖F‖ = ‖v‖ := (U).symm.norm_map _
  change ‖J (-(n:ℤ)) F - J n F‖^2 = _
  rw [norm_sub_sq (𝕜:=ℂ),(J _).norm_map,(J _).norm_map,identity,f]
  change ‖v‖^2-2*(inner ℂ ((P^n) F) ((P^n) F)).re + ‖v‖^2 = _
  rw [← show ‖(P^n) F‖^2 = (inner ℂ ((P^n) F) ((P^n) F)).re from
    norm_sq_eq_re_inner (𝕜:=ℂ) _, e]
  ring

theorem reading {T : H →L[ℂ] H} (step : IsWilsonStep μ₂ π₂ hπ₂ N β off T)
    (v : H) (n : ℕ) :
    letI : IsProbabilityMeasure ρ := groundLaw_probability ν d.Ω d.unit
    letI : IsMarkovKernel p := (row_facts μ₂ π₂ hπ₂ β off N d).2.1
    let J := pathObservation ρ p (row_facts μ₂ π₂ hπ₂ β off N d).2.2
    inner ℂ (J 0 ((U).symm v.val)) (J n ((U).symm v.val)) =
      inner ℂ v ((T^n) v) := by
  let : IsProbabilityMeasure ρ := groundLaw_probability ν d.Ω d.unit
  let : IsMarkovKernel p := (row_facts μ₂ π₂ hπ₂ β off N d).2.1
  have bal := (row_facts μ₂ π₂ hπ₂ β off N d).2.2
  have stat := YM.Coercivity.Reversible.stationary ρ p bal
  let F := (U).symm v.val
  let P := groundConjugate U (normalizedSlab A)
  have b := path_observation_pair ρ p bal stat P
    (ground_operator_action ν d.Ω d.pos K (slab_kernel_pos π₂ hπ₂ β _)) 0 n F
  rw [Nat.cast_zero,neg_zero,pow_zero,one_apply_eq_self] at b
  have chain (m : ℕ) : U ((P^m) F) = ((T^m) v).val := by
    induction m with
    | zero => simp [F]
    | succ m ih =>
      rw [pow_succ' P m,pow_succ' T m,mul_apply_eq_comp,mul_apply_eq_comp]
      unfold P at *
      rw [groundConjugate_intertwine,ih]
      obtain ⟨red,rfl⟩ := step
      rfl
  refine b.trans ?_
  rw [← (U).inner_map_map F _,chain,show U F = v.val from (U).apply_symm_apply _]
  rfl

variable [CompleteSpace (torusSector (suHaar 2) N)]

theorem twice_heated {T : H →L[ℂ] H} (step : IsWilsonStep μ₂ π₂ hπ₂ N β off T)
    {a : ℝ} (ha : 0 < a) (phys : ∃ ω : H, ∃ D : H →ₗ.[ℂ] H, VacuumHamiltonian T a ω D)
    (v : H) :
    arms d (hot T a v) (k a) =
      2*(returnAt T v (2*k a) - returnAt T v (4*k a)) := by
  obtain ⟨ω,D,h⟩ := phys
  have sym := (ProbeBridge.symm_norm T D ω ha h).1
  rw [arms_energy d step,twice _ _ sym,show 4*k a = 2*(k a+k a) by omega,
      twice _ _ sym,pow_add,mul_apply_eq_comp]
  rfl

#print axioms arms_energy
#print axioms reading
#print axioms twice_heated
end LongClock

