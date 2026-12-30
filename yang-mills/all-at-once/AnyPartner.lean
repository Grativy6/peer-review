import LatePair
/-! With any fixed finite bound on the first age, one constant
survives the spatial and mesh limits for ALL partners at once. -/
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



def UniformAt (i : ℕ × ℕ) (j : ℕ) (c : ℝ) :=
  ∀ v : series i, area2 (wait B i 1 (chosen B z i j)) (wait B i 1 v) ≤
    c * area2 (chosen B z i j) v

include nz matchAt in
theorem any_partner (N : ℕ) {c : ℝ} (cap : worst F N < c) :
    ∀ᶠ i in resolution, ∀ j ≤ N, UniformAt B z i j c := by
  have live := live_score D sa nn x nz
  have ash (j : ℕ) := shape D sa nn (x j)
  apply (eventually_all_finite (Set.finite_Iic N)).mpr
  intro j hj
  have strict : ∀ᶠ i in resolution,
      ‖wait B i 1 (chosen B z i j)‖^2 < c*‖chosen B z i j‖^2 := by
    apply fixed_ineq B D sa nn x z matchAt
    intro l hl
    have p := (covers ash live (hl.trans hj) hj).trans_lt cap
    have u := (div_lt_iff₀ (live l (j+1))).mp p
    change LastSignal.score D sa nn (x l) (j+1+1) < c*LastSignal.score D sa nn (x l) (j+1) at u
    rwa [LastSignal.score,LastSignal.score,← mul_div_assoc,
      div_lt_div_iff_of_pos_right (base_pos D sa nn (x l))] at u
  filter_upwards [strict,live_at B D sa nn x nz z matchAt j] with i h p
  intro v
  exact AllAtOnce.plane _ (firm B i 1).con _ _ (chosen B z i j)
    (Submodule.subset_span (by simp)) (by intro e; simp [e] at p) h.le

include unique total nz matchAt in
theorem finite_first (N : ℕ) :
    ∃ c : ℝ, 0 < c ∧ c < 1 ∧
      ∀ᶠ i in resolution, ∀ j ≤ N, UniformAt B z i j c := by
  have p := live_score D sa nn x nz
  obtain ⟨c,low,high⟩ := exists_between (under p (strict_loss D sa nn x Ω unique total nz) N)
  exact ⟨c,(above p N).trans low,high,any_partner B D sa nn x nz z matchAt N low⟩

open YM.Joint YM.Reflection YM.Ordered YM.RealTime
variable (U : R4 → H ≃ₗᵢ[ℂ] H)
    (add : ∀ a b y, U (a+b) y = U a (U b y))
    (clockU : ∀ t y, U (timeVector t) y = flow D sa t y)
    (boost : Boosts U)

include unique unit inv total nz matchAt add clockU boost in
theorem all_late_partners (j : ℕ) :
    ∃ c : ℝ, 0 < c ∧ c < 1 ∧ ∀ᶠ n in atTop, ∀ᶠ i in resolution,
      j < n ∧ shrunk B z i j n c := by
  obtain ⟨q₀,h,l,tail⟩ := finite_first B D sa nn x Ω unique total nz z matchAt j
  have fade := vanishes D sa nn x Ω unique unit inv total nz U add clockU boost
  have big : LastSignal.edge F < 2 :=
    (ceiling (fun k => shape D sa nn (x k))).trans_lt (by norm_num)
  have late := upper B D sa nn x nz z matchAt big fade j
  refine ⟨Real.sqrt q₀,Real.sqrt_pos.mpr h,?_,?_⟩
  · apply (sq_lt_sq₀ (Real.sqrt_nonneg _) zero_le_one).mp
    rwa [Real.sq_sqrt h.le,one_pow]
  filter_upwards [late,eventually_gt_atTop j] with n valid after
  filter_upwards [tail,valid] with i t start
  refine ⟨after,start.1,?_⟩
  rw [Real.sq_sqrt h.le]
  exact t _ le_rfl _

#print axioms any_partner
#print axioms finite_first
#print axioms all_late_partners
end AllAtOnce
