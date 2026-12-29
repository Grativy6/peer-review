import Roster
/-!
Rate fixed before the lattice is chosen, simultaneously for an
arbitrary fixed number of rounds. Unique vacuum required here.
-/
open MeasureTheory ProbabilityTheory Filter YM.Blocking YM.OperatorForm YM.PhysicalTime
  YM.Wilson YM.Wilson.TorusProbe YM.Marginal YM.Flux YM.Variational135
  Refresh TurnBack
open scoped ProbabilityTheory InnerProductSpace ComplexOrder Topology
noncomputable section
namespace BothTurns
set_option maxHeartbeats 5500000
set_option synthInstance.maxHeartbeats 490000
local notation "μ₂" => suHaar 2
local notation "π₂" => defining 2
local notation "hπ₂" => MatrixFamily.rep_continuous (definingFamily 2)

open LastSignal LongClock YM.Mosco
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


include nz in
theorem live_score (j n : ℕ) : 0 < F j n :=
  div_pos (FirstPositive.heat_pos D sa nn (x j) (nz j) _ (clock n).le)
    (base_pos D sa nn _)

include unique total nz in
theorem strict_loss (j n : ℕ) : F j (n+1) < F j n := by
  have law := ShortTime.heat_law D sa nn
  obtain ⟨sg,gen⟩ := heat_laws D sa nn
  have mem : x j ∈ D.kerᗮ := by
    rw [unique]
    change x j ∈ (↑(ℂ ∙ Ω)ᗮ : Set H)
    rw [← total]
    exact subset_closure (Submodule.subset_span (Set.mem_range_self j))
  let y := ((S 1)^(n+1)) (x j)
  have orth : y ∈ D.kerᗮ := by
    unfold y
    rw [law.unit]
    exact orbit_mem_complement sg D sa gen mem _ (by positivity)
  have ne : y ≠ 0 := by
    have e := live_score D sa nn x nz j n
    change 0 < raw D sa nn (x j) n / _ at e
    rw [LastSignal.read] at e
    intro h
    change 0 < ‖y‖^2 / _ at e
    simp [h] at e
  have mv : y-S 1 y ≠ 0 := by
    intro e
    have fix := kernel_of_single_step sg D sa gen nn zero_lt_one
      y (sub_eq_zero.mp e).symm
    exact ne (inner_self_eq_zero.mp (Submodule.inner_right_of_mem_orthogonal fix orth))
  have t : ‖y-S 1 y‖^2 + ‖S 1 y‖^2 ≤ ‖y‖^2 := law.firm zero_le_one y
  apply div_lt_div_of_pos_right _ (base_pos D sa nn _)
  rw [LastSignal.read,LastSignal.read,pow_succ' (S 1) (n+1),mul_apply_eq_comp]
  change ‖S 1 y‖^2 < ‖y‖^2
  linarith only [t,sq_pos_of_pos (norm_pos_iff.mpr mv)]

theorem enters (i : ℕ × ℕ) (n : ℕ) : winner B z i n ≤ n := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    rcases two_options circuit (board B z i) 1 n with h|h
    · unfold winner; rw [h]
      exact (Nat.unpair_left_le n).trans (Nat.le_succ _)
    · unfold winner; rw [h];exact ih.trans (Nat.le_succ _)

include nz matchAt in
theorem threshold (N : ℕ) {t : ℝ} (ht : 0 < t) (lt : t < rate F N) :
    ∀ᶠ i in resolution, ∀ n ≤ N, Here B z i n t := by
  have pos := live_score D sa nn x nz
  have roster_test : ∀ᶠ i in resolution, ∀ n ≤ N, ∀ j ≤ N, Detect B (z j) n t i := by
    apply (eventually_all_finite (Set.finite_Iic N)).mpr
    intro n hn
    apply (eventually_all_finite (Set.finite_Iic N)).mpr
    intro j hj
    have u := covers (fun j => shape D sa nn (x j)) pos
      (show j ≤ N from hj) (show n ≤ N from hn)
    rw [← calibrate pos N] at u
    have r := (div_lt_iff₀ (pos j (n+1))).mp (u.trans_lt (strict_q lt))
    change score D sa nn (x j) (n+2) < q t * score D sa nn (x j) (n+1) at r
    rw [score,score,← mul_div_assoc,div_lt_div_iff_of_pos_right (base_pos D sa nn _)] at r
    exact to_tick B _ (matched B D sa nn x z matchAt j) n ht r
  filter_upwards [roster_test] with i e
  intro n hn
  exact e n hn _ ((enters B z i n).trans hn)

include unique total nz matchAt in
theorem finite_window (N : ℕ) :
    0 < rate F N ∧
    ∀ t : ℝ, 0 < t → t < rate F N →
    ∀ᶠ depth : ℕ in atTop, ∀ᶠ volume : ℕ in atTop,
      ∀ n ≤ N, Here B z (depth,volume) n t :=
  ⟨positive_rate (live_score D sa nn x nz)
      (strict_loss D sa nn x Ω unique total nz) N,
    fun _ ht lt => (nested _).mp (threshold B D sa nn x nz z matchAt N ht lt)⟩

include unit inv total nz in
theorem exact_remaining {m : ℝ} (hm : 0 < m) :
    ContinuumSpectralConclusion D sa S Ω m ↔ ∀ N, m ≤ rate F N := by
  rw [spectral_iff D sa nn x Ω unit inv total ⟨0,nz 0⟩ m hm]
  have pos := live_score D sa nn x nz
  have h := fun j => shape D sa nn (x j)
  constructor
  · intro e N
    by_contra! no
    have less := strict_q no
    rw [calibrate pos] at less
    have le : worst F N ≤ edge F := Finset.sup'_le _ _ fun j _ => below h _ _
    exact less.not_ge (le.trans e)
  intro each
  apply le_of_tendsto (limit h pos)
  apply Eventually.of_forall
  intro N
  rw [← calibrate pos]
  rcases (each N).eq_or_lt with e|e
  · exact (congrArg q e.symm).le
  exact (strict_q e).le

#print axioms live_score
#print axioms strict_loss
#print axioms enters
#print axioms threshold
#print axioms finite_window
#print axioms exact_remaining
end BothTurns
