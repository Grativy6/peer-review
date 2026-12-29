import BeforeMixing
/-! The factor two is exact in the limit. No assertion about
attaining an endpoint on a finite lattice is needed. -/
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


theorem scale {a t d : ℝ} (ha : 0 < a) (ht : 0 < t)
    (small : d*(1+t*a) < 2*t) : d*a ≤ 2*(1-exp (-t*a)) := by
  have pos : 0 < 1+t*a := by positivity
  have cmp : exp (-t*a) ≤ (1+t*a)⁻¹ := by
    rw [neg_mul,Real.exp_neg]
    rw [← one_div,← one_div]
    exact one_div_le_one_div_of_le pos (by linarith only [Real.add_one_le_exp (t*a)])
  have e : d*a ≤ 2*(1-(1+t*a)⁻¹) := by
    apply le_of_mul_le_mul_right _ pos
    rw [mul_assoc (2:ℝ),sub_mul,inv_mul_cancel₀ pos.ne']
    linarith only [mul_lt_mul_of_pos_right small ha]
  linarith only [e,cmp]

include nz matchAt in
theorem can_pay {m d : ℝ} (hd : 0 < d) (lt : d < 2*m)
    (works : ∀ N, m ≤ rate F N) : Priced B z d := by
  obtain ⟨t,dt,tm⟩ := exists_between (show d/2 < m by linarith)
  have ht : 0 < t := (half_pos hd).trans dt
  have lim : Tendsto (fun i => d*(1+t*mesh A i)) resolution (𝓝 d) := by
    simpa using (((mesh_zero A).const_mul t).const_add 1).const_mul d
  intro N
  have : resolution.NeBot := nonempty_resolution
  apply Eventually.frequently
  filter_upwards [threshold B D sa nn x nz z matchAt N ht (tm.trans_le (works N)),
      live_at B D sa nn x nz z matchAt N,
      lim.eventually (gt_mem_nhds (show d < 2*t by linarith))] with i hits pos small
  have live : 0 < ‖chosen B z i N‖ :=
    norm_pos_iff.mpr (by intro h; simp [h] at pos)
  refine ⟨{N},fun _ => 1,by simp,by simpa only [budget,Finset.sum_singleton,norm_one,one_mul] using live,?_⟩
  simp only [budget,mix,Finset.sum_singleton,norm_one,one_mul,one_smul]
  exact (mul_le_mul_of_nonneg_right (scale (B.spacing_pos (cell i)) ht small) pos.le).trans
    (hits N le_rfl)

include unit inv total nz matchAt in
theorem exact_price {m : ℝ} (hm : 0 < m) :
    (∀ N, m ≤ rate F N) ↔ ∀ d, 0 < d → d < 2*m → Priced B z d := by
  constructor
  · intro works d hd h
    exact can_pay B D sa nn x nz z matchAt hd h works
  intro tests N
  by_contra! no
  obtain ⟨d,l,h⟩ := exists_between (show max 0 (2*rate F N) < 2*m by
    exact max_lt (by linarith) (by linarith))
  have p := (le_max_left _ _).trans_lt l
  have w := (le_max_right _ _).trans_lt l
  linarith only [w,priced_rate B D sa nn x Ω unit inv total nz z matchAt p (tests d p h) N]

#print axioms scale
#print axioms can_pay
#print axioms exact_price
end StandingRoom
