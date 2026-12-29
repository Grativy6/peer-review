import SeparatedRounds
/-!
Quantitative transfer under the release's boost conjugacies and
time identification. Existence in SeparatedRounds needs neither.
-/
open MeasureTheory ProbabilityTheory Filter YM.Blocking YM.OperatorForm YM.PhysicalTime
  YM.Wilson YM.Wilson.TorusProbe YM.Marginal YM.Flux YM.Variational135
  Refresh TurnBack
open scoped ProbabilityTheory InnerProductSpace ComplexOrder Topology
noncomputable section
namespace SecondVoice
set_option maxHeartbeats 5500000
set_option synthInstance.maxHeartbeats 490000
local notation "μ₂" => suHaar 2
local notation "π₂" => defining 2
local notation "hπ₂" => MatrixFamily.rep_continuous (definingFamily 2)

open StandingRoom BothTurns LastSignal LongClock YM.Mosco
open Real (exp exp_pos log)
attribute [local instance] LongClock.full
variable {u : ℕ → ℝ} {A : ℝ} (B : Family u A)

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (D : H →ₗ.[ℂ] H) (sa : IsSelfAdjoint D)
    (nn : ∀ u : D.domain, 0 ≤ (inner ℂ u.val (D u)).re)
local notation "S" => heatFlow D sa nn
variable (x : ℕ → H) (Ω : H) (unique : D.ker = ℂ ∙ Ω) (unit : ‖Ω‖ = 1) (inv : Ω ∈ D.ker)
    (total : closure (↑(Submodule.span ℂ (Set.range x)) : Set H) = ↑(ℂ ∙ Ω)ᗮ)
    (nz : ∀ i, x i ≠ 0)
local notation "F" => (fun i => score D sa nn (x i))

variable (z : ℕ → ∀ i, series i)
    (matchAt : ∀ j, ∃ b, Tendsto (see B (z j) 1) resolution (𝓝 b) ∧
      ∀ n, Tendsto (see B (z j) (2*(n+1))) resolution (𝓝 (raw D sa nn (x j) n)))


open YM.Joint YM.Reflection YM.Ordered YM.RealTime
variable (U : R4 → H ≃ₗᵢ[ℂ] H)
    (add : ∀ a b y, U (a+b) y = U a (U b y))
    (clockU : ∀ t y, U (timeVector t) y = flow D sa t y)
    (boost : Boosts U)

local notation "E" => energy D sa nn x
local notation "Gap" => ContinuumSpectralConclusion D sa S Ω

include total add clockU boost in
theorem no_line {m : ℝ} (hm : 0 < m) (y : H) :
    ¬ Line D sa nn m y := by
  intro l
  have : TopologicalSpace.SeparableSpace H := separable x Ω total
  apply no_chorus U add hm boost l.2.1
  intro t
  exact (clockU _ _).trans (clock_phase D sa (generator D sa nn l) t)

include total unique nz unit inv matchAt add clockU boost
theorem at_value {d : ℝ} (hd : 0 < d) (hits : repeatPairs B z d) :
    Gap (d/2) := by
  obtain ⟨he,g⟩ := sparse_positive B D sa nn x Ω unique unit inv total nz z matchAt hd hits
  have mem (j) : x j ∈ D.kerᗮ := by
    rw [unique]
    change x j ∈ (↑(ℂ ∙ Ω)ᗮ : Set H)
    rw [← total]
    exact subset_closure (Submodule.subset_span (Set.mem_range_self j))
  have f := if_silent D sa nn g.2.2.1.2.2.2
    (no_line D sa nn x Ω total U add clockU boost he) x mem
  rw [calibrated D sa nn x nz] at f
  exact (spectral_iff D sa nn x Ω unit inv total ⟨0,nz 0⟩ _ (half_pos hd)).mpr
    (sparse_cap B D sa nn x nz z matchAt hd hits f)

theorem spread {d : ℝ} (hd : 0 < d) (hits : repeatPairs B z d) :
    (∀ N, d/2 ≤ rate F N) ∧
    ∀ r : ℝ, 0 < r → r < d → ∀ j n, ∀ᶠ i in resolution, can B z r i j n := by
  have g := at_value B D sa nn x Ω unique unit inv total nz z matchAt U add clockU boost hd hits
  have h := (exact_remaining D sa nn x Ω unit inv total nz (half_pos hd)).mp g
  exact ⟨h,fun _ p lt => all_pairs B D sa nn x nz z matchAt p (by linarith only [lt]) h⟩

theorem value_iff {m : ℝ} (hm : 0 < m) :
    Gap m ↔ ∀ d : ℝ, 0 < d → d < 2*m → repeatPairs B z d := by
  constructor
  · intro g d pos lt
    have h := (exact_remaining D sa nn x Ω unit inv total nz hm).mp g
    have : resolution.NeBot := nonempty_resolution
    apply frequent B z (start:=0)
    exact fun j _ n _ => (all_pairs B D sa nn x nz z matchAt pos lt h j n).frequently
  intro ok
  apply (exact_remaining D sa nn x Ω unit inv total nz hm).mpr
  intro N
  by_contra! no
  obtain ⟨d,l,t⟩ := exists_between (show max 0 (2*rate F N) < 2*m by
    exact max_lt (by linarith) (by linarith))
  have p := (le_max_left _ _).trans_lt l
  have a := (spread B D sa nn x Ω unique unit inv total nz z matchAt U add clockU boost
    p (ok d p t)).1 N
  linarith only [a,(le_max_right _ _).trans_lt l]

#print axioms no_line
#print axioms at_value
#print axioms spread
#print axioms value_iff
end SecondVoice
