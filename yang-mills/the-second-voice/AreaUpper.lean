import CrossCooling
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



section Geometric
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

theorem squeeze_area (P : V →L[ℂ] V) (u v : V) {a c r : ℝ}
    (hr : 0 < r) (gap : r^2 + (c*a)^2 < c^2)
    (first : ‖P u‖^2 < r*‖u‖^2) (second : ‖P v‖^2 < r*‖v‖^2)
    (apart : ‖inner ℂ u v‖ ≤ a*‖u‖*‖v‖) :
    0 < area2 u v ∧ area2 (P u) (P v) ≤ c^2 * area2 u v := by
  have pos : 0 < ‖u‖^2 * ‖v‖^2 := by
    have x := pos_of_mul_pos_right ((sq_nonneg _).trans_lt first) hr.le
    have y := pos_of_mul_pos_right ((sq_nonneg _).trans_lt second) hr.le
    exact mul_pos x y
  have right := mul_le_mul first.le second.le (sq_nonneg _) (mul_nonneg hr.le (sq_nonneg _))
  have cauchy := pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm (𝕜:=ℂ) (P u) (P v)) 2
  rw [mul_pow] at cauchy
  have left := pow_le_pow_left₀ (norm_nonneg _) apart 2
  rw [mul_pow,mul_pow] at left
  have cmp : area2 (P u) (P v) < c^2 * area2 u v := by
    unfold area2
    linarith only [right,mul_lt_mul_of_pos_right gap pos,
      mul_le_mul_of_nonneg_left left (sq_nonneg c),sq_nonneg ‖inner ℂ (P u) (P v)‖]
  exact ⟨pos_of_mul_pos_right ((sub_nonneg.mpr cauchy).trans_lt cmp) (sq_nonneg _),cmp.le⟩
end Geometric

include nz matchAt in
theorem upper {c : ℝ} (high : edge F < c)
    (fade : Fades D sa nn x (edge F)) (j : ℕ) :
    ∀ᶠ n in atTop, ∀ᶠ i in resolution, shrunk B z i j n c := by
  obtain ⟨r,l,h⟩ := exists_between high
  have pr := (edge_pos D sa nn x nz).trans l
  have pc := pr.trans h
  let a := (c-r)/c
  have ha : 0 < a := div_pos (sub_pos.mpr h) pc
  have gap : r^2 + (c*a)^2 < c^2 := by
    rw [show c*a=c-r from mul_div_cancel₀ _ pc.ne']
    linarith only [mul_pos pr (sub_pos.mpr h)]
  have bounds (k : ℕ) : ∀ᶠ i in resolution,
      ‖wait B i 1 (chosen B z i k)‖^2 < r*‖chosen B z i k‖^2 := by
    apply fixed_ineq B D sa nn x z matchAt
    intro y _
    have p := live_score D sa nn x nz y (k+1)
    have u := (div_lt_iff₀ p).mp ((below (fun m => shape D sa nn (x m)) y (k+1)).trans_lt l)
    change score D sa nn (x y) (k+1+1) < r * score D sa nn (x y) (k+1) at u
    rwa [score,score,← mul_div_assoc,div_lt_div_iff_of_pos_right (base_pos _ _ _ _)] at u
  filter_upwards [angles B D sa nn x nz z matchAt fade j ha] with n t
  filter_upwards [bounds j,bounds n,t] with i k l m
  exact squeeze_area (wait B i 1) _ _ pr gap k l m

include nz matchAt in
theorem area_frequent {c : ℝ} (high : edge F < c)
    (fade : Fades D sa nn x (edge F)) : reads B z c := by
  have : resolution.NeBot := nonempty_resolution
  apply Eventually.frequently
  filter_upwards with j
  apply Eventually.frequently
  filter_upwards [upper B D sa nn x nz z matchAt high fade j,eventually_gt_atTop j] with n h hn
  exact ⟨hn,h.frequently⟩

#print axioms squeeze_area
#print axioms upper
#print axioms area_frequent
end SecondVoice
