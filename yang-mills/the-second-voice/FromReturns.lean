import OneBlock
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



include nz matchAt in
theorem faded_bound {c : ℝ} (test : seriesTest B z c)
    (fade : Fades D sa nn x (edge F)) : edge F ≤ c := by
  by_contra! high
  let R := edge F
  have pos : 0 < R := edge_pos D sa nn x nz
  have cap : R ≤ 1 := ceiling (fun i => shape D sa nn (x i))
  let e := (R-c)/4
  have he : 0 < e := div_pos (sub_pos.mpr high) (by norm_num)
  have room : c < R-2*e := by unfold e R;linarith
  have a := late_edge B D sa nn x nz z matchAt he
  obtain ⟨j,later,hj⟩ := (test.and_eventually a).exists
  obtain ⟨b,hb,cold⟩ := old_fades B D sa nn x nz z matchAt pos fade j
  have u : 0 < (b:ℝ) := by exact_mod_cast hb
  let d := R^b/4/(b:ℝ)
  have hd : 0 < d := by unfold d;positivity
  have budget : (b:ℝ)*d ≤ R^b/4 := (mul_div_cancel₀ _ u.ne').le
  obtain ⟨n,⟨_,good⟩,hn,near⟩ := (later.and_eventually
    (a.and (late_edge B D sa nn x nz z matchAt hd))).exists
  apply good
  filter_upwards [hj,hn,near,cold] with i l r h v
  exact blocked B z i he room l r (separate B i b pos cap v budget h.2.le)

include total unique nz matchAt in
theorem block_positive {c : ℝ} (lt : c < 1) (h : seriesTest B z c) :
    edge F < 1 := by
  apply lt_of_le_of_ne (ceiling (fun j => shape D sa nn (x j)))
  intro eq
  have cold : Fades D sa nn x (edge F) := by
    rw [eq]
    intro j
    simp only [one_pow,div_one]
    exact cool_label D sa nn x Ω unique total j
  exact lt.not_ge (eq.ge.trans (faded_bound B D sa nn x nz z matchAt h cold))

include unit inv total unique nz matchAt in
theorem block_common {c : ℝ} (lt : c < 1) (h : seriesTest B z c) :
    Uniform D sa nn x := by
  have below := block_positive B D sa nn x Ω unique total nz z matchAt lt h
  have p : 0 < energy D sa nn x :=
    div_pos (neg_pos.mpr (Real.log_neg (edge_pos D sa nn x nz) below)) (by norm_num)
  exact (uniform_iff D sa nn x Ω unit inv total nz).mpr
    ⟨_,p,(spectral_iff D sa nn x Ω unit inv total ⟨0,nz 0⟩ _ p).mpr
      (calibrated D sa nn x nz).ge⟩

include nz matchAt in
theorem always {c : ℝ} (lt : edge F < c) (j n : ℕ) :
    ∀ᶠ i in resolution, block B z i j n c := by
  have pos := live_score D sa nn x nz
  have sh := fun l => shape D sa nn (x l)
  have one (l : ℕ) : ∀ᶠ i in resolution,
      board B z i l (j+2) < c * board B z i l (j+1) := by
    have b := (div_lt_iff₀ (pos l (j+1))).mp ((below sh l (j+1)).trans_lt lt)
    exact (board_limit B D sa nn x z matchAt l (j+2)).eventually_lt
      ((board_limit B D sa nn x z matchAt l (j+1)).const_mul _) b
  have fin : ∀ᶠ i in resolution, ∀ l ≤ j,
      board B z i l (j+2) < c * board B z i l (j+1) :=
    (eventually_all_finite (Set.finite_Iic j)).mpr fun l _ => one l
  filter_upwards [fin,live_at B D sa nn x nz z matchAt j] with i w l
  refine ⟨chosen B z i j,Submodule.subset_span (by simp),fun zero => ?_,?_⟩
  · simp [zero] at l
  have k := w _ (enters B z i j)
  have d : 0 < 1+arrival B (champion B z i j) 0 i :=
    add_pos_of_pos_of_nonneg zero_lt_one (board_pos _ _ _ _ _)
  rw [board,board,← mul_div_assoc,div_lt_div_iff_of_pos_right d] at k
  rw [wait_return,raw_chosen]
  exact k.le

open YM.Joint YM.Reflection YM.Ordered YM.RealTime
variable (U : R4 → H ≃ₗᵢ[ℂ] H)
    (add : ∀ a b y, U (a+b) y = U a (U b y))
    (clockU : ∀ t y, U (timeVector t) y = flow D sa t y)
    (boost : Boosts U)

include unit inv total unique nz matchAt add clockU boost in
theorem full_block {c : ℝ} (lt : c < 1) (test : seriesTest B z c) :
    edge F ≤ c := by
  have u := block_common B D sa nn x Ω unique unit inv total nz z matchAt lt test
  obtain ⟨he,g,_⟩ := best D sa nn x Ω unit inv total nz u
  have mem (j) : x j ∈ D.kerᗮ := by
    rw [unique]
    change x j ∈ (↑(ℂ ∙ Ω)ᗮ : Set H)
    rw [← total]
    exact subset_closure (Submodule.subset_span (Set.mem_range_self j))
  have f := if_silent D sa nn g.2.2.1.2.2.2
    (no_line D sa nn x Ω total U add clockU boost he) x mem
  rw [calibrated D sa nn x nz] at f
  exact faded_bound B D sa nn x nz z matchAt test f

include unit inv total unique nz matchAt add clockU boost in
theorem common_lower {m : ℝ} (hm : 0 < m) (test : seriesTest B z (q m)) :
    (∀ N, m ≤ rate F N) ∧
    (∀ d : ℝ, 0 < d → d < 2*m → ∀ j n, ∀ᶠ i in resolution, can B z d i j n) := by
  have low : q m < 1 := by rw [← show q 0 = 1 by simp [q]];exact strict_q hm
  have k := full_block B D sa nn x Ω unique unit inv total nz z matchAt U add clockU boost low test
  have h := (exact_remaining D sa nn x Ω unit inv total nz hm).mp
    ((spectral_iff D sa nn x Ω unit inv total ⟨0,nz 0⟩ m hm).mpr k)
  exact ⟨h,fun _ p r => all_pairs B D sa nn x nz z matchAt p r h⟩

#print axioms faded_bound
#print axioms block_positive
#print axioms block_common
#print axioms always
#print axioms full_block
#print axioms common_lower
end SecondVoice
