import OneStep
import RunningLimit
/-!
Compare neighboring time slices of one prepared signal in the
stationary Wilson path law. Heating uses the actual transfer.
-/
open MeasureTheory ProbabilityTheory Filter YM.Blocking YM.OperatorForm YM.PhysicalTime
  YM.Wilson YM.Wilson.TorusProbe YM.Marginal YM.Flux YM.Variational135
  Refresh TurnBack
open scoped ProbabilityTheory InnerProductSpace ComplexOrder Topology
noncomputable section
namespace LastSignal
set_option maxHeartbeats 5500000
set_option synthInstance.maxHeartbeats 490000
local notation "μ₂" => suHaar 2
local notation "π₂" => defining 2
local notation "hπ₂" => MatrixFamily.rep_continuous (definingFamily 2)

open LongClock Real YM.Mosco
attribute [local instance] LongClock.full
variable {u : ℕ → ℝ} {A : ℝ} (B : Family u A)

variable (v : ∀ i, series i)
def arrival (n : ℕ) (i : ℕ × ℕ) := returnAt (trans B i) (v i) (index (mesh A i) n)
def prepared (n : ℕ) (i : ℕ × ℕ) := (trans B i ^ ((n+2)*k (mesh A i))) (v i)
def jump (n : ℕ) (i : ℕ × ℕ) :=
  let y := prepared B v n i
  ‖atSite (B.d (cell i)) 0 y - atSite (B.d (cell i)) 1 y‖^2

def Detect (n : ℕ) (m : ℝ) (i : ℕ × ℕ) :=
  2*(1-exp (-m*mesh A i))*‖prepared B v n i‖^2 ≤ jump B v n i

theorem jump_identity (n : ℕ) (i : ℕ × ℕ) :
    jump B v n i = 2*(‖prepared B v n i‖^2 -
      (inner ℂ (prepared B v n i) (trans B i (prepared B v n i))).re) := by
  let y := prepared B v n i
  have e : inner ℂ (atSite (B.d (cell i)) 0 y) (atSite (B.d (cell i)) 1 y) =
      inner ℂ y (((trans B i)^1) y) := LongClock.reading (B.d (cell i)) (B.step (cell i)) y 1
  rw [pow_one] at e
  unfold jump
  dsimp only
  rw [norm_sub_sq (𝕜:=ℂ),LinearIsometry.norm_map,LinearIsometry.norm_map]
  change ‖y‖^2 - 2*(inner ℂ (atSite (B.d (cell i)) 0 y) (atSite (B.d (cell i)) 1 y)).re
    + ‖y‖^2 = 2*(‖y‖^2 - (inner ℂ y (trans B i y)).re)
  rw [e]
  ring

theorem detect_iff (n : ℕ) (m : ℝ) (i : ℕ × ℕ) :
    Detect B v n m i ↔
    (inner ℂ (prepared B v n i) (trans B i (prepared B v n i))).re ≤
      exp (-m*mesh A i)*‖prepared B v n i‖^2 := by
  rw [Detect,jump_identity]
  constructor <;> intro h <;> linarith only [h]

theorem at_cutoff (n : ℕ) (m : ℝ) (hm : 0 < m) (i : ℕ × ℕ) :
    (Detect B v n m i → arrival B v (n+1) i ≤ q m * arrival B v n i) ∧
    (¬ Detect B v n m i →
        q (m*(1+mesh A i))*arrival B v (n+1) i ≤ arrival B v (n+2) i) := by
  have ha := B.spacing_pos (cell i)
  have laws := B.law (cell i)
  have sym := (ProbeBridge.symm_norm _ _ _ ha (B.physical (cell i))).1
  have p := bracket ha hm n (returnAt (trans B i) (v i))
    (LongClock.returns _ _ ha laws).pos (paired _ _ ha laws)
  have e : index (mesh A i) (n+1) = 2*((n+2)*k (mesh A i)) := by
    rw [index,mul_assoc]
  have test : Detect B v n m i ↔
      returnAt (trans B i) (v i) (index (mesh A i) (n+1)+1) ≤
        exp (-m*mesh A i)*arrival B v (n+1) i := by
    rw [detect_iff,arrival,e,PairedRate.odd_return _ _ sym,TurnBack.twice _ _ sym]
    rfl
  exact ⟨fun yes => p.1 (test.mp yes),fun no => p.2 (lt_of_not_ge (mt test.mpr no))⟩

theorem match_times {b : ℝ} (one : Tendsto (see B v 1) resolution (𝓝 b))
    {g : ℕ → ℝ} (obs : ∀ n, Tendsto (see B v (2*(n+1))) resolution (𝓝 (g n))) (n : ℕ) :
    Tendsto (arrival B v n) resolution (𝓝 (g n)) :=
  rounded (trans B) (mesh A) v (fun i => B.spacing_pos (cell i)) (mesh_zero A)
    (fun i => B.law (cell i)) one _ (by omega) (obs n)

variable {g : ℕ → ℝ} (limits : ∀ n, Tendsto (arrival B v n) resolution (𝓝 (g n)))
include limits in
theorem from_tick (n : ℕ) {m : ℝ} (hm : 0 < m)
    (hit : ∃ᶠ i in resolution, Detect B v n m i) : g (n+1) ≤ q m * g n :=
  le_of_tendsto_of_tendsto_of_frequently (limits (n+1)) ((limits n).const_mul _)
    (hit.mono fun i yes => (at_cutoff B v n m hm i).1 yes)

include limits in
theorem to_tick (n : ℕ) {m : ℝ} (hm : 0 < m)
    (strong : g (n+2) < q m * g (n+1)) : ∀ᶠ i in resolution, Detect B v n m i := by
  have ct : Continuous q := by unfold q;fun_prop
  have t : Tendsto (fun i => m*(1+mesh A i)) resolution (𝓝 m) := by
    simpa using ((mesh_zero A).const_add 1).const_mul m
  filter_upwards [(limits (n+2)).eventually_lt
    (((ct.tendsto m).comp t).mul (limits (n+1))) strong] with i h
  by_contra no
  exact h.not_ge ((at_cutoff B v n m hm i).2 no)

#print axioms jump_identity
#print axioms detect_iff
#print axioms at_cutoff
#print axioms match_times
#print axioms from_tick
#print axioms to_tick
end LastSignal

