import AreaTest
/-! Coherent cross terms disappear in the nested late-round limit.
Only positive-time diagonal matching is used. -/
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



theorem across (i : ℕ × ℕ) (b : ℕ) {R e h : ℝ} (hr : 0 < R) (cap : R ≤ 1)
    {u v : series i} (low : ‖wait B i (2*b) u‖ ≤ h*R^b*‖u‖)
    (fine : (b:ℝ)*e ≤ h*R^b)
    (err : ‖wait B i 2 v - (R:ℂ) • v‖ ≤ e*‖v‖) :
    ‖inner ℂ u v‖ ≤ 2*h*‖u‖*‖v‖ := by
  let w := wait B i (2*b) v - ((R^b:ℝ):ℂ) • v
  have u₁ : ‖w‖ ≤ h*R^b*‖v‖ :=
    (block_err B i hr cap err b).trans (mul_le_mul_of_nonneg_right fine (norm_nonneg _))
  have id : ((R^b:ℝ):ℂ) * inner ℂ u v =
      inner ℂ (wait B i (2*b) u) v - inner ℂ u w := by
    unfold w
    rw [symmetric,inner_sub_right,inner_smul_right,sub_sub_cancel]
  apply le_of_mul_le_mul_left _ (pow_pos hr b)
  have nu : ‖((R^b:ℝ):ℂ)‖ = R^b := by
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (pow_pos hr _)]
  conv_lhs => lhs; rw [← nu]
  rw [← norm_mul,id]
  refine (norm_sub_le _ _).trans ?_
  apply (add_le_add ((norm_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_right low (norm_nonneg _))) ((norm_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_left u₁ (norm_nonneg _)))).trans_eq
  ring

theorem heated_err (i : ℕ × ℕ) (n : ℕ) {R e : ℝ} (p : 0 < R) (k : R ≤ 1)
    (he : 0 < e) (h : Resembles B z i n R (min (R/2) (e*(R/2)))) :
    ‖wait B i 2 (chosen B z i n) - (R:ℂ) • chosen B z i n‖ ≤
      e*‖chosen B z i n‖ := by
  let v := old B z i n
  have d : ‖err B i R v‖ ≤ R/2*‖v‖ :=
    h.2.le.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (norm_nonneg _))
  have bound : R/2*‖v‖ ≤ ‖wait B i 1 v‖ := by
    apply (sq_le_sq₀ (by positivity) (norm_nonneg _)).mp
    rw [mul_pow]
    apply le_trans _ (diagonal B i R (R/2) v d)
    exact mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg _)
  have cost : ‖err B i R v‖ ≤ e*(R/2)*‖v‖ :=
    h.2.le.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) (norm_nonneg _))
  have a := ((firm B i 1).con (err B i R v)).trans cost
  change ‖wait B i 1 (wait B i 2 v - (R:ℂ) • v)‖ ≤ _ at a
  rw [map_sub,map_smul,compose,show 1+2=2+1 by decide,← compose B i 2 1,mul_assoc] at a
  rw [← reheated B z i n]
  exact a.trans (mul_le_mul_of_nonneg_left bound he.le)

include matchAt in
theorem fixed_ineq (j b : ℕ) (p : ℝ) (h : ∀ l ≤ j,
    raw D sa nn (x l) (j+1+b) < p*raw D sa nn (x l) (j+1)) :
    ∀ᶠ i in resolution, ‖wait B i b (chosen B z i j)‖^2 < p*‖chosen B z i j‖^2 := by
  have available : ∀ᶠ i in resolution, ∀ l ≤ j,
      arrival B (z l) (j+1+b) i < p*arrival B (z l) (j+1) i :=
    (eventually_all_finite (Set.finite_Iic j)).mpr fun l k =>
      (matched B D sa nn x z matchAt l _).eventually_lt
        ((matched B D sa nn x z matchAt l _).const_mul _) (h l k)
  filter_upwards [available] with i yes
  rw [wait_return,raw_chosen]
  exact yes _ (enters B z i j)

include nz matchAt in
theorem angles (fade : Fades D sa nn x (edge F)) (j : ℕ) {a : ℝ} (ha : 0 < a) :
    ∀ᶠ n in atTop, ∀ᶠ i in resolution, ‖inner ℂ (chosen B z i j) (chosen B z i n)‖ ≤
      a * ‖chosen B z i j‖ * ‖chosen B z i n‖ := by
  let R := edge F
  have p : 0 < R := edge_pos D sa nn x nz
  have cap : R ≤ 1 := ceiling (fun i => shape D sa nn (x i))
  have shift : Tendsto (fun b : ℕ => j+1+2*b) atTop atTop :=
    tendsto_atTop_mono (f:=fun b : ℕ => b) (fun _ => by omega) tendsto_id
  have f : ∀ᶠ b : ℕ in atTop, ∀ l ≤ j,
      raw D sa nn (x l) (j+1+2*b) < (a/2*R^b)^2 * raw D sa nn (x l) (j+1) := by
    apply (eventually_all_finite (Set.finite_Iic j)).mpr
    intro l _
    have pos : 0 < raw D sa nn (x l) (j+1) :=
      FirstPositive.heat_pos D sa nn _ (nz l) _ (clock _).le
    filter_upwards [((fade l).comp shift).eventually (gt_mem_nhds
      (show 0 < (a/2)^2 * raw D sa nn (x l) (j+1)/R^(j+1) by positivity))] with b low
    change raw D sa nn (x l) (j+1+2*b)/R^(j+1+2*b) < _ at low
    rw [pow_add,show R^(2*b) = (R^b)^2 by rw [← pow_mul,mul_comm 2 b]] at low
    field_simp at low ⊢
    linarith only [low]
  obtain ⟨b,gt,h⟩ := ((eventually_gt_atTop 0).and f).exists
  have cold := fixed_ineq B D sa nn x z matchAt j (2*b) _ h
  have bp : 0 < (b:ℝ) := by exact_mod_cast gt
  let e := (a/2*R^b)/b
  have he : 0 < e := by unfold e; positivity
  have budget : (b:ℝ)*e ≤ a/2*R^b := (mul_div_cancel₀ _ bp.ne').le
  filter_upwards [late_edge B D sa nn x nz z matchAt
    (show 0 < min (R/2) (e*(R/2)) by positivity)] with n near
  filter_upwards [cold,near] with i u v
  have r := heated_err B z i n p cap he v
  have t : ‖wait B i (2*b) (chosen B z i j)‖ ≤ a/2*R^b*‖chosen B z i j‖ := by
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    rw [mul_pow];exact u.le
  simpa only [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)] using across B i b p cap t budget r

#print axioms across
#print axioms heated_err
#print axioms fixed_ineq
#print axioms angles
end SecondVoice
