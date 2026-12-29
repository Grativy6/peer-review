import CutoffContest
/-!
Fixed labels have matched diagonal returns. A cofinal success with
changing winners can force an exact lower bound for the entire sector.
Conversely the spectral bound forces each strictly smaller test at
each fixed round on all sufficiently refined, large lattices.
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

def Here (i : ℕ × ℕ) (n : ℕ) (m : ℝ) :=
  Detect B (z (winner B z i n)) n m i

def Seen (m : ℝ) := Cofinal resolution (fun i n => Here B z i n m)

include matchAt in
theorem board_limit (j n : ℕ) :
    Tendsto (fun i => board B z i j n) resolution (𝓝 (F j n)) :=
  (matched B D sa nn x z matchAt j n).div
    ((matched B D sa nn x z matchAt j 0).const_add 1) (base_pos D sa nn _).ne'

include unit inv total nz matchAt
theorem obstruction {m : ℝ} (hm : 0 < m)
    (bad : ¬ ContinuumSpectralConclusion D sa S Ω m) :
    ∃ N, ∀ᶠ i in resolution, ∀ n ≥ N, ¬ Here B z i n m := by
  have fail := mt (all_iff D sa nn x Ω unit inv total ⟨0,nz 0⟩ m hm).mpr bad
  have e := vanishing_error (q_pos m)
  obtain ⟨N,never⟩ := uniform_failure (fun i => shape D sa nn (x i)) (board_shape B z)
    (board_limit B D sa nn x z matchAt) LastSignal.returns
    (fun i => exact_screen _ (board_shape B z i)) (q_pos m) e e fail
  exact ⟨N,never.mono fun i loss n hn yes => loss n hn (hit_pass B z hm i n yes)⟩

theorem cofinal_suffices {m : ℝ} (hm : 0 < m) (seen : Seen B z m) :
    ContinuumSpectralConclusion D sa S Ω m := by
  by_contra no
  obtain ⟨N,never⟩ := obstruction B D sa nn x Ω unit inv total nz z matchAt hm no
  obtain ⟨i,⟨n,hn,yes⟩,loss⟩ := ((seen N).and_eventually never).exists
  exact loss n hn yes

theorem fixed_round {m : ℝ} (hm : 0 < m)
    (gap : ContinuumSpectralConclusion D sa S Ω m)
    {t : ℝ} (ht : 0 < t) (lt : t < m) (n : ℕ) :
    ∀ᶠ i in resolution, Here B z i n t := by
  apply candidates B z (p:=fun j i => Detect B (z j) n t i) _ n
  intro j
  have all := (all_iff D sa nn x Ω unit inv total ⟨0,nz 0⟩ m hm).mp gap
  have cap := (cap_iff D sa nn _ m).mp (all j) (n+1)
  have pos : 0 < raw D sa nn (x j) (n+1) :=
    FirstPositive.heat_pos D sa nn _ (nz _) _ (clock _).le
  exact to_tick B _ (matched B D sa nn x z matchAt j) n ht
    (cap.trans_lt (mul_lt_mul_of_pos_right (strict_q lt) pos))

theorem cutoff_iff {m : ℝ} (hm : 0 < m) :
    ContinuumSpectralConclusion D sa S Ω m ↔ ∀ t, 0 < t → t < m → Seen B z t := by
  constructor
  · intro gap t ht lt N
    have : resolution.NeBot := nonempty_resolution
    exact ((fixed_round B D sa nn x Ω unit inv total nz z matchAt hm gap ht lt N).mono
      fun _ h => ⟨N,le_rfl,h⟩).frequently
  intro pass
  apply (one_tick_iff B D sa nn x Ω unit inv total nz z matchAt hm).mpr
  intro t ht lt
  obtain ⟨r,tr,rm⟩ := exists_between lt
  have hr := ht.trans tr
  have gap := cofinal_suffices B D sa nn x Ω unit inv total nz z matchAt hr (pass r hr rm)
  exact (one_tick_iff B D sa nn x Ω unit inv total nz z matchAt hr).mp gap t ht tr

theorem exists_common :
    (∃ m : ℝ, 0 < m ∧ ContinuumSpectralConclusion D sa S Ω m) ↔
      ∃ t : ℝ, 0 < t ∧ Seen B z t := by
  constructor
  · rintro ⟨m,hm,gap⟩
    obtain ⟨t,ht,lt⟩ := exists_between hm
    exact ⟨t,ht,(cutoff_iff B D sa nn x Ω unit inv total nz z matchAt hm).mp gap t ht lt⟩
  · rintro ⟨t,ht,ok⟩
    exact ⟨t,ht,cofinal_suffices B D sa nn x Ω unit inv total nz z matchAt ht ok⟩

#print axioms board_limit
#print axioms obstruction
#print axioms cofinal_suffices
#print axioms fixed_round
#print axioms cutoff_iff
#print axioms exists_common
end LastSignal

