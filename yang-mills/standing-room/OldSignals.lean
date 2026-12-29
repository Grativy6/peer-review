import AllLate
/-! Every fixed early winner eventually cools. No uniform exponent
and no matching of mixed inner products are assumed. -/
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


include unique total in
theorem cool_label (j : ℕ) : Tendsto (raw D sa nn (x j)) atTop (𝓝 0) := by
  have orth : x j ∈ D.kerᗮ := by
    rw [unique]
    change x j ∈ (↑(ℂ ∙ Ω)ᗮ : Set H)
    rw [← total]
    exact subset_closure (Submodule.subset_span (Set.mem_range_self j))
  have e := heat_limit D sa nn (x j)
  rw [kernelProjection_eq_zero_of_mem_orthogonal D sa orth] at e
  have ct : Continuous (fun v : H => (inner ℂ (x j) v).re) := by fun_prop
  unfold raw
  simpa only [inner_zero_right,Complex.zero_re,Function.comp_def] using
    ((ct.tendsto 0).comp (e.comp LastSignal.unbounded))

include unique total nz matchAt
theorem cooling (old : ℕ) {c : ℝ} (hc : 0 < c) :
    ∀ᶠ b in atTop, ∀ᶠ i in resolution,
      ‖wait B i b (chosen B z i old)‖ < c*‖chosen B z i old‖ := by
  have fixed (j : ℕ) :
      ∀ᶠ b : ℕ in atTop, ∀ᶠ i in resolution,
        arrival B (z j) (old+1+b) i < c^2 * arrival B (z j) (old+1) i := by
    have h : 0 < c^2 * raw D sa nn (x j) (old+1) := mul_pos (sq_pos_of_pos hc)
      (FirstPositive.heat_pos D sa nn _ (nz j) _ (clock _).le)
    have t : Tendsto (fun b : ℕ => old+1+b) atTop atTop :=
      tendsto_atTop_mono (f:=fun b : ℕ => b) (fun _ => by omega) tendsto_id
    filter_upwards [((cool_label D sa nn x Ω unique total j).comp t).eventually
      (gt_mem_nhds h)] with b lt
    exact (matched B D sa nn x z matchAt j (old+1+b)).eventually_lt
      ((matched B D sa nn x z matchAt j (old+1)).const_mul _) lt
  have all : ∀ᶠ b : ℕ in atTop, ∀ j ≤ old, ∀ᶠ i in resolution,
      arrival B (z j) (old+1+b) i < c^2 * arrival B (z j) (old+1) i :=
    (eventually_all_finite (Set.finite_Iic old)).mpr fun j _ => fixed j
  filter_upwards [all] with b ok
  have t : ∀ᶠ i in resolution, ∀ j ≤ old,
      arrival B (z j) (old+1+b) i < c^2 * arrival B (z j) (old+1) i :=
    (eventually_all_finite (Set.finite_Iic old)).mpr ok
  filter_upwards [t] with i sign
  apply (sq_lt_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [wait_return,mul_pow,raw_chosen]
  exact sign _ (enters B z i old)

theorem old_bank (r : ℕ) {c : ℝ} (hc : 0 < c) :
    ∀ᶠ b in atTop, ∀ᶠ i in resolution, ∀ j ≤ r,
      ‖wait B i b (chosen B z i j)‖ < c*‖chosen B z i j‖ := by
  have h : ∀ᶠ b in atTop, ∀ j ≤ r, ∀ᶠ i in resolution,
      ‖wait B i b (chosen B z i j)‖ < c*‖chosen B z i j‖ :=
    (eventually_all_finite (Set.finite_Iic r)).mpr
      fun j _ => cooling B D sa nn x Ω unique total nz z matchAt j hc
  exact h.mono fun _ f => (eventually_all_finite (Set.finite_Iic r)).mpr f

include unit inv
theorem escape (none : ¬ ∃ m : ℝ, 0 < m ∧ ContinuumSpectralConclusion D sa S Ω m)
    (r : ℕ) {c : ℝ} (hc : 0 < c) :
    ∃ N, ∀ᶠ i in resolution, ∀ n ≥ N, ∀ j ≤ r, ¬ Near B z i j n c := by
  have he : 0 < c/2 := half_pos hc
  obtain ⟨b,h⟩ := (old_bank B D sa nn x Ω unique total nz z matchAt r he).exists
  obtain ⟨m,hm,marg⟩ := small_rate b he
  obtain ⟨N,late⟩ := lose B D sa nn x Ω unit inv total nz z matchAt hm
    (fun yes => none ⟨m,hm,yes⟩)
  refine ⟨N,?_⟩
  filter_upwards [late,h] with i all cold
  intro n hn j hj yes
  have live : 0 < ‖chosen B z i n‖ :=
    norm_pos_iff.mpr (fun zero => by
      have p := (future B z i n (q_pos m) (all n hn) b).1
      simp [zero] at p)
  exact apart B z i n b (q_pos m) he marg (all n hn)
    (convert_near B z (b:=b) he (by rw [show c-c/2=c/2 by ring]; exact cold j hj) live yes)

theorem recurring (r : ℕ) {c : ℝ} (hc : 0 < c)
    (hits : Cofinal resolution (fun i n => ∃ j ≤ r, Near B z i j n c)) :
    ∃ m : ℝ, 0 < m ∧ ∀ N, m ≤ rate F N := by
  suffices ∃ m : ℝ, 0 < m ∧ ContinuumSpectralConclusion D sa S Ω m by
    obtain ⟨m,hm,g⟩ := this
    exact ⟨m,hm,(exact_remaining D sa nn x Ω unit inv total nz hm).mp g⟩
  by_contra no
  obtain ⟨N,late⟩ := escape B D sa nn x Ω unique unit inv total nz z matchAt no r hc
  obtain ⟨i,⟨n,hn,j,hj,yes⟩,bad⟩ := ((hits N).and_eventually late).exists
  exact bad n hn j hj yes

#print axioms cool_label
#print axioms cooling
#print axioms old_bank
#print axioms escape
#print axioms recurring
end StandingRoom
