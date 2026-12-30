import SpatialFloor
/-! The area limit from The Second Voice protects every direction in a winner plane.
It suffices to test the moment estimate on planes surviving two blocks. -/
open MeasureTheory ProbabilityTheory Filter YM.Blocking YM.OperatorForm YM.PhysicalTime
  YM.Wilson YM.Wilson.TorusProbe YM.Marginal YM.Flux YM.Variational135
  Refresh TurnBack
open scoped ProbabilityTheory InnerProductSpace ComplexOrder Topology Classical
noncomputable section
namespace Pool
open AllAtOnce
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



variable {strict : Bool}

def Survives (i : ℕ × ℕ) (j n : ℕ) (c : ℝ) :=
  0 < startArea B z i j n ∧
  ∀ w ∈ Submodule.span ℂ ({chosen B z i j, chosen B z i n}: Set (series i)), w ≠ 0 →
    c*‖w‖ < ‖wait B i 1 w‖ ∧ c*‖wait B i 1 w‖ < ‖wait B i 1 (wait B i 1 w)‖

theorem all_directions (t : ℕ × ℕ × ℕ × ℕ) {c : ℝ} (hc : 0 ≤ c)
    (pos : 0 < startArea B z t.2.2 t.1 t.2.1)
    (good : c < fraction B z t) : Survives B z t.2.2 t.1 t.2.1 c := by
  let i := t.2.2
  let P := wait B i 1
  refine ⟨pos,?_⟩
  intro w mem live
  have first : c * ‖w‖ < ‖P w‖ := by
    by_contra! bound
    have drop := pow_le_pow_left₀ (norm_nonneg _) bound 2
    rw [mul_pow] at drop
    have h := AllAtOnce.plane P (firm B i 1).con _ _ w mem live drop
    exact (not_le.mpr good) ((Real.sqrt_le_iff).mpr ⟨hc,(div_le_iff₀ pos).mpr h⟩)
  refine ⟨first,?_⟩
  have h := norm_inner_le_norm (𝕜:=ℂ) w (P (P w))
  have self : inner ℂ (P w) (P w) = inner ℂ w (P (P w)) :=
    StandingRoom.symmetric B i 1 _ _
  rw [← self,inner_self_eq_norm_sq_to_K,norm_pow] at h
  change ‖((‖P w‖ : ℝ) : ℂ)‖ ^ 2 ≤ _ at h
  rw [Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (norm_nonneg _)] at h
  have hn := norm_pos_iff.mpr live
  have hn' := lt_of_le_of_lt (mul_nonneg hc hn.le) first
  apply lt_of_mul_lt_mul_left _ hn.le
  change ‖w‖ * (c * ‖P w‖) < ‖w‖ * ‖P (P w)‖
  linarith only [h,mul_lt_mul_of_pos_right first hn']

include unique unit inv total nz matchAt in
theorem if_no_common (no : ¬ Common B z) {c : ℝ} (hc : 0 ≤ c) (lt : c < 1) :
    ∀ᶠ t in stages, Survives B z t.2.2 t.1 t.2.1 c := by
  have high : edge F = 1 := by
    apply le_antisymm (ceiling (fun j => shape D sa nn (x j)))
    by_contra! lt
    have e := (positive_iff D sa nn x Ω unit inv total ⟨0,nz 0⟩).mpr (by linarith)
    exact no ((common_iff B D sa nn x Ω unit inv total nz z matchAt).mpr
      ((uniform_iff D sa nn x Ω unit inv total nz).mpr e))
  have fade : Fades D sa nn x (edge F) := by
    rw [high]
    intro j
    simp only [one_pow,div_one]
    exact cool_label D sa nn x Ω unique total j
  obtain ⟨valid,lim⟩ := ratio_limit B D sa nn x nz z matchAt fade
  rw [high] at lim
  filter_upwards [valid,lim.eventually (lt_mem_nhds lt)] with t ht h
  exact all_directions B z t hc ht.2 h

include unique unit inv total nz matchAt in
theorem slow_enough {c K d : ℝ} (hc : 0 ≤ c) (lt : c < 1)
    (hk : 0 < K) (hd : 0 < d)
    (cond : Late (fun i j n e => Survives B z i j n c → Rich B z strict K i j n e) d) :
    Common B z := by
  by_contra no
  have survive := if_no_common B D sa nn x Ω unique unit inv total nz z matchAt no hc lt
  apply no
  apply common_from_plan B D sa nn x Ω unique unit inv total nz z matchAt
    (strict:=strict) (div_pos hd hk)
  apply sufficient B z hk
  apply (cond.and_eventually (eventually_curry_iff.mp survive)).mono
  rintro j ⟨hj,sj⟩
  apply (hj.and_eventually (eventually_curry_iff.mp sj)).mono
  rintro n ⟨⟨jn,hn⟩,sn⟩
  exact ⟨jn,(hn.and_eventually sn).mono fun i hi => hi.1 hi.2⟩

#print axioms all_directions
#print axioms if_no_common
#print axioms slow_enough
end Pool
