import StrictLoss
/-! Sparse successes on single winners feed the target for every fixed
pair. No boost data are needed for the upper bound against all partners. -/
open MeasureTheory ProbabilityTheory Filter YM.Blocking YM.OperatorForm YM.PhysicalTime
  YM.Wilson YM.Wilson.TorusProbe YM.Marginal YM.Flux YM.Variational135
  Refresh TurnBack
open scoped ProbabilityTheory InnerProductSpace ComplexOrder Topology Classical
noncomputable section
namespace AllAtOnce
set_option maxHeartbeats 5500000
set_option synthInstance.maxHeartbeats 490000
local notation "μ₂" => suHaar 2
local notation "π₂" => defining 2
local notation "hπ₂" => MatrixFamily.rep_continuous (definingFamily 2)

open SecondVoice StandingRoom BothTurns LastSignal LongClock YM.Mosco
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
local notation "F" => (fun i => LastSignal.score D sa nn (x i))

variable (z : ℕ → ∀ i, series i)
    (matchAt : ∀ j, ∃ b, Tendsto (see B (z j) 1) resolution (𝓝 b) ∧
      ∀ n, Tendsto (see B (z j) (2*(n+1))) resolution (𝓝 (raw D sa nn (x j) n)))



include unit inv total nz matchAt in
theorem all_partners {d : ℝ} (hd : 0 < d)
    (hit : Cofinal resolution (fun i n => bright B z i n d))
    {c : ℝ} (high : q (unitRate d) < c) (N : ℕ) :
    ∀ᶠ i in resolution, ∀ j ≤ N, UniformAt B z i j c := by
  have m := unit_positive hd
  have gap := winner_estimate B D sa nn x Ω unit inv total nz z matchAt hd hit
  have e := (spectral_iff D sa nn x Ω unit inv total ⟨0,nz 0⟩ (unitRate d) m).mp gap
  have h := fun j => shape D sa nn (x j)
  apply any_partner B D sa nn x nz z matchAt N
  apply lt_of_le_of_lt _ (e.trans_lt high)
  exact Finset.sup'_le _ _ fun j _ => below h _ _

open YM.Joint YM.Reflection YM.Ordered YM.RealTime
variable (U : R4 → H ≃ₗᵢ[ℂ] H)
    (add : ∀ a b y, U (a+b) y = U a (U b y))
    (clockU : ∀ t y, U (timeVector t) y = flow D sa t y)
    (boost : Boosts U)

include unique unit inv total nz matchAt add clockU boost in
theorem from_one_list {d : ℝ} (hd : 0 < d)
    (hit : Cofinal resolution (fun i n => bright B z i n d))
    {c : ℝ} (high : exp (-(d / (4 * AllAtOnce.price))) < c) :
    ∀ j, ∀ᶠ n in atTop, ∀ᶠ i in resolution, j<n ∧ shrunk B z i j n c := by
  have m := unit_positive hd
  have gap := winner_estimate B D sa nn x Ω unit inv total nz z matchAt hd hit
  have a := (spectral_iff D sa nn x Ω unit inv total ⟨0,nz 0⟩ (unitRate d) m).mp gap
  have eq : q (unitRate d) = exp (-(d / (4 * AllAtOnce.price))) := by
    rw [q,sq,← Real.exp_add,unitRate]
    congr 1
    have p := price_pos
    field_simp
    ring
  have fade := vanishes D sa nn x Ω unique unit inv total nz U add clockU boost
  intro j
  filter_upwards [eventually_gt_atTop j,upper B D sa nn x nz z matchAt
    (a.trans_lt (eq.trans_lt high)) fade j] with n greater p
  exact p.mono fun i site => ⟨greater,site⟩

/- Conversely, a vanishing gap would suppress every admissible spatial
bill, uniformly on the nested tail of pairs. -/
include unique unit inv total nz matchAt in
theorem silent_pairs (no : ¬ Common B z) {d : ℝ} (hd : 0 < d) :
    ∀ᶠ j in atTop, ∀ᶠ n in atTop, ∀ᶠ i in resolution,
    ∀ v ∈ Submodule.span ℂ ({wait B i 1 (chosen B z i j),
      wait B i 1 (chosen B z i n)} : Set (series i)), v ≠ 0 →
      ∀ (ψ : C(Config i,ℂ)) (p : Grid i (beta u i)), Represents B i v ψ →
        combined B i p ψ < d*mesh A i*‖v‖^2 := by
  have quiet : ¬ OftenEnd B z d :=
    fun h => no (common_from_grid B D sa nn x Ω unique unit inv total nz z matchAt hd h)
  unfold OftenEnd at quiet
  filter_upwards [not_frequently.mp quiet] with j fail
  filter_upwards [not_frequently.mp fail,eventually_gt_atTop j] with n nope gt
  filter_upwards [not_frequently.mp (fun e => nope ⟨gt,e⟩ :
    ¬ ∃ᶠ i in resolution, EndTest B z i j n d)] with i low
  intro v mem live ψ p id
  exact lt_of_not_ge fun le => low ⟨v,mem,live,ψ,p,id,le⟩

#print axioms all_partners
#print axioms from_one_list
#print axioms silent_pairs
end AllAtOnce
