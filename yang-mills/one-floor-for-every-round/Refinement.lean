import Winners
/-! The finite-site certificate goes to zero even before paying for
the density contrast or the small-rotation word budget. -/
open MeasureTheory ProbabilityTheory Filter YM.Blocking YM.OperatorForm YM.PhysicalTime
  YM.Wilson YM.Wilson.TorusProbe YM.Marginal YM.Flux YM.Variational135
  Refresh TurnBack AllAtOnce OrchardDirection
open scoped ProbabilityTheory InnerProductSpace ComplexOrder Topology Classical
noncomputable section
open Pool RareResponse
namespace SiteFloor
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 500000
open SecondVoice StandingRoom BothTurns LastSignal LongClock YM.Mosco
attribute [local instance] LongClock.full
variable {u : ℕ → ℝ} {A : ℝ} (B : Family u A)
variable {i : ℕ × ℕ}
local notation "π₂" => defining 2
local notation "ν" => BothTurns.law i


def envelope (A : ℝ) (i : ℕ × ℕ) :=
  1 / (6 * A * ((i.2:ℝ)+2)^3 * (4:ℝ)^i.1)

theorem exact_ceiling (A : ℝ) (i : ℕ × ℕ) :
    1 / (2 * (Fintype.card (Edge i):ℝ) * mesh A i) = envelope A i := by
  rw [link_count]
  unfold envelope
  change 1 / (2 * ((↑(3 * ((i.2+2)*2^i.1)^3 : ℕ)):ℝ) * (A/2^i.1)) = _
  push_cast
  congr 1
  rw [show (4:ℝ) = 2^2 by norm_num, ← pow_mul, mul_comm 2 i.1, pow_mul, mul_pow]
  field_simp
  ring

theorem vanishes_mesh (h : 0 < A) :
    Tendsto (envelope A) resolution (𝓝 0) := by
  have lim : Tendsto (fun l : ℕ => (1/(6*A)) / (4:ℝ)^l) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))
  have high : Tendsto (fun i : ℕ × ℕ => (1/(6*A)) / (4:ℝ)^i.1) resolution (𝓝 0) := by
    apply tendsto_def.mpr
    intro s hs
    apply (nested _).mpr
    filter_upwards [lim.eventually hs] with l hl
    exact Eventually.of_forall fun _ => hl
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds high
  · intro i; unfold envelope; positivity
  intro i
  unfold envelope
  change _ ≤ 1 / (6*A) / (4:ℝ)^i.1
  rw [← div_mul_eq_div_div]
  apply one_div_le_one_div_of_le (by positivity)
  have h1 : 1 ≤ (i.2:ℝ)+2 := by linarith [Nat.cast_nonneg (α:=ℝ) i.2]
  exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by positivity) (one_le_pow₀ h1)) (by positivity)

theorem vanishes_volume (h : 0 < A) (l : ℕ) :
    Tendsto (fun v : ℕ => envelope A (l,v)) atTop (𝓝 0) := by
  have m : Tendsto (fun v : ℕ => (v:ℝ)+2) atTop atTop :=
    tendsto_atTop_mono (fun v => le_add_of_nonneg_right (by norm_num)) tendsto_natCast_atTop_atTop
  have p := (tendsto_pow_atTop (α:=ℝ) (show (3:ℕ) ≠ 0 by decide)).comp m
  have t := tendsto_const_nhds (x:=1/(6*A*(4:ℝ)^l)) |>.div_atTop p
  apply t.congr'
  filter_upwards with v
  change 1/(6*A*4^l)/((v:ℝ)+2)^3 = 1/(6*A*((v:ℝ)+2)^3*4^l)
  field_simp

theorem site_schedule :
    ∃ d : ℕ × ℕ → ℝ, (∀ i, 0 < d i) ∧ Tendsto d resolution (𝓝 0) ∧
    (∀ l, Tendsto (fun v => d (l,v)) atTop (𝓝 0)) ∧
    (∀ i, evenSite i → ∀ (z : ℕ → ∀ i, series i) (j n : ℕ),
      0 < startArea B z i j n → RareResponse.Test B z true i j n (d i)) := by
  choose m M k par using parameters B
  let d := fun i => coefficient A i (m i) (M i) (k i)
  have hA : 0 < A := by
    have a : 0 < A / 2^(0:ℕ) := B.spacing_pos (cell (0,0))
    simpa using a
  have lo (i) : 0 < d i := positive_coefficient B (par i)
  have hi (i) : d i ≤ envelope A i := (SiteFloor.ceiling B (par i)).trans_eq (exact_ceiling A i)
  refine ⟨d,lo,?_,?_,fun i ev => each_pair B ev (par i)⟩
  · exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (vanishes_mesh hA) (fun i => (lo i).le) hi
  intro l
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (vanishes_volume hA l) (fun v => (lo (l,v)).le) (fun v => hi (l,v))

#print axioms exact_ceiling
#print axioms vanishes_mesh
#print axioms vanishes_volume
#print axioms site_schedule
end SiteFloor
