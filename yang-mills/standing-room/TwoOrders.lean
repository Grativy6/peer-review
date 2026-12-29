import Subtract
/-!
A common continuum rate is insensitive to a vanishing vacuum admixture
in one probe. Passing indefinitely on a fixed cutoff is not.
-/
open MeasureTheory ProbabilityTheory Filter YM.Blocking YM.OperatorForm YM.PhysicalTime
  YM.Wilson YM.Wilson.TorusProbe YM.Marginal YM.Flux YM.Variational135
  Refresh TurnBack
open scoped ProbabilityTheory InnerProductSpace ComplexOrder Topology
noncomputable section
namespace StandingRoom
set_option maxHeartbeats 5500000
set_option synthInstance.maxHeartbeats 490000
local notation "μ₂" => suHaar 2
local notation "π₂" => defining 2
local notation "hπ₂" => MatrixFamily.rep_continuous (definingFamily 2)

open BothTurns LastSignal LongClock YM.Mosco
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


def SameLattice :=
  ∃ t : ℝ, 0 < t ∧ ∀ᶠ i in resolution, ∀ n, Here B z i n t

theorem clean_required (good : SameLattice B z) :
    ∀ᶠ i in resolution, ∀ j, inner ℂ (vac B i) (z j i) = 0 := by
  obtain ⟨m,hm,all⟩ := good
  filter_upwards [all] with i ok
  intro j
  by_contra dirty
  obtain ⟨n,no⟩ := (speck B z i j dirty hm).exists
  exact no (ok n)

variable (clean : ∀ i, inner ℂ (vac B i) (z 0 i) = 0)
include clean in
theorem fails_fixed : ¬ SameLattice B (speckled B z) := by
  rintro ⟨t,ht,all⟩
  have : resolution.NeBot := nonempty_resolution
  obtain ⟨i,good⟩ := all.exists
  obtain ⟨n,no⟩ := (loses_forever B z clean i ht).exists
  exact no (good n)

include clean unit inv total nz matchAt in
theorem split_orders :
    (Common B (speckled B z) ↔ Common B z) ∧ ¬ SameLattice B (speckled B z) ∧
      (∀ i, ∀ t : ℝ, 0 < t → ∀ᶠ n in atTop, ¬ Here B (speckled B z) i n t) ∧
      Tendsto (fun i => ‖speckled B z 0 i - z 0 i‖) resolution (𝓝 0) := by
  have again (j : ℕ) : ∃ b, Tendsto (see B (speckled B z j) 1) resolution (𝓝 b) ∧
      ∀ n, Tendsto (see B (speckled B z j) (2*(n+1))) resolution (𝓝 (raw D sa nn (x j) n)) := by
    obtain ⟨b,h,r⟩ := matchAt j
    exact ⟨b,same_limits B z clean j 1 h,fun n => same_limits B z clean j _ (r n)⟩
  refine ⟨(common_iff B D sa nn x Ω unit inv total nz _ again).trans
      (common_iff B D sa nn x Ω unit inv total nz z matchAt).symm,
    fails_fixed B z clean,fun i _ hp => loses_forever B z clean i hp,?_⟩
  simp_rw [dist_zero]
  exact mesh_zero A

#print axioms clean_required
#print axioms fails_fixed
#print axioms split_orders
end StandingRoom
