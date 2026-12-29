import Neighbor
/-!
The test at an arbitrarily late round needs just the chosen label.
Within a round take volume first and refinement second. No uniform
rate of convergence in the labels or the times is assumed.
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

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (D : H →ₗ.[ℂ] H) (sa : IsSelfAdjoint D)
    (nn : ∀ u : D.domain, 0 ≤ (inner ℂ u.val (D u)).re)
local notation "S" => heatFlow D sa nn
variable (x : ℕ → H) (Ω : H) (unit : ‖Ω‖ = 1) (inv : Ω ∈ D.ker)
    (total : closure (↑(Submodule.span ℂ (Set.range x)) : Set H) = ↑(ℂ ∙ Ω)ᗮ)
    (nz : ∀ i, x i ≠ 0)
local notation "F" => (fun i => score D sa nn (x i))

variable (z : ℕ → ∀ i, series i)
    (matchAt : ∀ j, ∃ b, Tendsto (see B (z j) 1) resolution (𝓝 b) ∧
      ∀ n, Tendsto (see B (z j) (2*(n+1))) resolution (𝓝 (raw D sa nn (x j) n)))
local notation "W" => (choose circuit F 1)

def Recurs (m : ℝ) :=
  ∃ᶠ n in atTop, ∃ᶠ i in resolution, Detect B (z (W n)) n m i

include matchAt in
theorem matched (j n : ℕ) :
    Tendsto (arrival B (z j) n) resolution (𝓝 (raw D sa nn (x j) n)) := by
  obtain ⟨_,one,obs⟩ := matchAt j
  exact match_times B _ one obs n

theorem strict_q {m t : ℝ} (lt : t < m) : q m < q t := by
  simp only [q,sq,← exp_add,exp_lt_exp]
  linarith

theorem nonempty_resolution : resolution.NeBot := by
  apply neBot_iff.mpr
  intro empty
  have ef : ∀ᶠ _ in resolution, False := by rw [empty]; simp
  obtain ⟨_,h⟩ := ((nested (fun _ => False)).mp ef).exists
  exact h.exists.choose_spec

include unit inv total nz matchAt

theorem winner_suffices {m : ℝ} (hm : 0 < m) (again : Recurs B D sa nn x z m) :
    ContinuumSpectralConclusion D sa S Ω m := by
  apply (last_signal D sa nn x Ω unit inv total ⟨0,nz 0⟩ m hm).mpr
  apply again.mono
  intro n stages
  have r := from_tick B (z (W n)) (matched B D sa nn x z matchAt (W n)) n hm stages
  dsimp only
  linarith only [r]

theorem every_round {m : ℝ} (hm : 0 < m)
    (gap : ContinuumSpectralConclusion D sa S Ω m)
    {t : ℝ} (ht : 0 < t) (lt : t < m) (n : ℕ) :
    ∀ᶠ i in resolution, Detect B (z (W n)) n t i := by
  have all := (all_iff D sa nn x Ω unit inv total ⟨0,nz 0⟩ m hm).mp gap
  have cap := (cap_iff D sa nn _ m).mp (all (W n)) (n+1)
  have pos : 0 < raw D sa nn (x (W n)) (n+1) :=
    FirstPositive.heat_pos D sa nn _ (nz _) _ (clock _).le
  exact to_tick B _ (matched B D sa nn x z matchAt (W n)) n ht
    (cap.trans_lt (mul_lt_mul_of_pos_right (strict_q lt) pos))

theorem one_tick_iff {m : ℝ} (hm : 0 < m) :
    ContinuumSpectralConclusion D sa S Ω m ↔ ∀ t, 0 < t → t < m → Recurs B D sa nn x z t := by
  constructor
  · intro gap t ht lt
    have : resolution.NeBot := nonempty_resolution
    exact (Eventually.of_forall fun n =>
      (every_round B D sa nn x Ω unit inv total nz z matchAt hm gap ht lt n).frequently).frequently
  intro pass
  apply (spectral_iff D sa nn x Ω unit inv total ⟨0,nz 0⟩ m hm).mpr
  have ct : Continuous q := by unfold q;fun_prop
  apply ge_of_tendsto (ct.continuousWithinAt (s:=Set.Iio m) (x:=m))
  have less : ∀ᶠ t in 𝓝[<] m, t < m := self_mem_nhdsWithin
  filter_upwards [less,mem_nhdsWithin_of_mem_nhds (lt_mem_nhds hm)] with t lt ht
  have pos : 0 < t := ht
  exact (spectral_iff D sa nn x Ω unit inv total ⟨0,nz 0⟩ t pos).mp
    (winner_suffices B D sa nn x Ω unit inv total nz z matchAt pos (pass t pos lt))

theorem if_no_separation
    (none : ¬ ∃ m : ℝ, 0 < m ∧ ContinuumSpectralConclusion D sa S Ω m)
    {t : ℝ} (ht : 0 < t) :
    ∀ᶠ n in atTop, ∀ᶠ depth : ℕ in atTop, ∀ᶠ volume : ℕ in atTop,
      ¬ Detect B (z (W n)) n t (depth,volume) := by
  have fail : ¬ Recurs B D sa nn x z t :=
    fun ok => none ⟨t,ht,winner_suffices B D sa nn x Ω unit inv total nz z matchAt ht ok⟩
  unfold Recurs at fail
  rw [not_frequently] at fail
  filter_upwards [fail] with n h
  exact (nested _).mp (not_frequently.mp h)

#print axioms matched
#print axioms nonempty_resolution
#print axioms strict_q
#print axioms winner_suffices
#print axioms every_round
#print axioms one_tick_iff
#print axioms if_no_separation
end LastSignal

