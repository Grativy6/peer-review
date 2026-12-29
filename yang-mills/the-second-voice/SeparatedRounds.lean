import NoChorus
/-! Any common positive threshold on a nested cofinal set of pairs
suffices for existence. The threshold need not pass on every fixed
pair. This first result uses no spacetime covariance. -/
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



def repeatPairs (d : ℝ) :=
  ∃ᶠ j in atTop, ∃ᶠ n in atTop, j < n ∧ ∃ᶠ i in resolution, can B z d i j n

theorem frequent {start : ℕ} {d : ℝ} (h : pairs B z start d) : repeatPairs B z d := by
  apply Eventually.frequently
  filter_upwards [eventually_ge_atTop start] with j l
  apply Eventually.frequently
  filter_upwards [eventually_gt_atTop j] with n k
  exact ⟨k,h _ l _ k⟩

include nz matchAt in
theorem sparse_cap {d : ℝ} (hd : 0 < d) (often : repeatPairs B z d)
    (fade : Fades D sa nn x (edge F)) : edge F ≤ q (d/2) := by
  by_contra! high
  have loses := sharp_miss B D sa nn x nz z matchAt (half_pos hd) high fade
  rw [show 2*(d/2)=d by ring] at loses
  obtain ⟨j,hj,l⟩ := (often.and_eventually loses).exists
  obtain ⟨n,⟨_,good⟩,bad⟩ := (hj.and_eventually l).exists
  exact good bad

include unique total nz matchAt in
theorem below_one {d : ℝ} (hd : 0 < d) (h : repeatPairs B z d) :
    edge F < 1 := by
  have le := ceiling (fun j => shape D sa nn (x j))
  apply lt_of_le_of_ne le
  intro eq
  have cold : Fades D sa nn x (edge F) := by
    rw [eq]
    intro j
    simp only [one_pow,div_one]
    exact cool_label D sa nn x Ω unique total j
  have c := sparse_cap B D sa nn x nz z matchAt hd h cold
  have p : q (d/2) < 1 := by
    rw [← show q 0 = 1 by simp [q]]
    exact strict_q (half_pos hd)
  exact p.not_ge (eq.ge.trans c)

include unit inv total nz matchAt unique in
theorem sparse_positive {d : ℝ} (hd : 0 < d) (h : repeatPairs B z d) :
    0 < energy D sa nn x ∧ ContinuumSpectralConclusion D sa S Ω (energy D sa nn x) := by
  have l := below_one B D sa nn x Ω unique total nz z matchAt hd h
  have pos : 0 < energy D sa nn x :=
    div_pos (neg_pos.mpr (Real.log_neg (edge_pos D sa nn x nz) l)) (by norm_num)
  exact ⟨pos,(spectral_iff D sa nn x Ω unit inv total ⟨0,nz 0⟩ _ pos).mpr
    (calibrated D sa nn x nz).ge⟩

include nz matchAt in
theorem all_pairs {m d : ℝ} (hd : 0 < d) (lt : d < 2*m)
    (works : ∀ N, m ≤ rate F N) (j n : ℕ) :
    ∀ᶠ i in resolution, can B z d i j n := by
  obtain ⟨t,dt,tm⟩ := exists_between (show d/2 < m by linarith)
  have ht : 0 < t := (half_pos hd).trans dt
  have lim : Tendsto (fun i => d*(1+t*mesh A i)) resolution (𝓝 d) := by
    simpa using (((mesh_zero A).const_mul t).const_add 1).const_mul d
  filter_upwards [threshold B D sa nn x nz z matchAt j ht (tm.trans_le (works j)),
      live_at B D sa nn x nz z matchAt j,
      lim.eventually (gt_mem_nhds (show d < 2*t by linarith))] with i hits pos small
  refine ⟨chosen B z i j,Submodule.subset_span (by simp),?_,sub_nonpos.mpr ?_⟩
  · intro h; simp [h] at pos
  exact (mul_le_mul_of_nonneg_right (StandingRoom.scale (B.spacing_pos (cell i)) ht small)
    pos.le).trans (hits j le_rfl)

include unit inv total nz matchAt unique in
theorem sparse_iff : Uniform D sa nn x ↔ ∃ d : ℝ, 0 < d ∧ repeatPairs B z d := by
  constructor
  · intro works
    obtain ⟨d,p,win⟩ := (existence B D sa nn x Ω unique unit inv total nz z matchAt 0).mpr works
    exact ⟨d,p,frequent B z win⟩
  rintro ⟨d,hd,h⟩
  exact (uniform_iff D sa nn x Ω unit inv total nz).mpr
    ⟨_,sparse_positive B D sa nn x Ω unique unit inv total nz z matchAt hd h⟩

#print axioms frequent
#print axioms sparse_cap
#print axioms below_one
#print axioms sparse_positive
#print axioms all_pairs
#print axioms sparse_iff
end SecondVoice
