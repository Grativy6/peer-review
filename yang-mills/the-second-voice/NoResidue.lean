import LongWait
/-! Vanishing after removal of the actual leading exponential. -/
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



def Fades (r : ℝ) :=
  ∀ j, Tendsto (fun n => raw D sa nn (x j) n / r^n) atTop (𝓝 0)

include nz in
theorem edge_pos : 0 < edge F :=
  (div_pos (live_score D sa nn x nz 0 1) (live_score D sa nn x nz 0 0)).trans_le
    (below (fun j => shape D sa nn (x j)) 0 0)

include nz matchAt in
theorem old_fades {R : ℝ} (hr : 0 < R) (fade : Fades D sa nn x R) (n : ℕ) :
    ∃ b : ℕ, 0 < b ∧ ∀ᶠ i in resolution,
      ‖wait B i (2*b) (old B z i n)‖ ≤ R^b/4*‖old B z i n‖ := by
  have shift : Tendsto (fun b : ℕ => n+2*b) atTop atTop :=
    tendsto_atTop_mono (f:=fun b : ℕ => b) (fun _ => by omega) tendsto_id
  have fixed (j : ℕ) : ∀ᶠ b : ℕ in atTop, ∀ᶠ i in resolution,
      arrival B (z j) (n+2*b) i < (R^b/4)^2 * arrival B (z j) n i := by
    have p : 0 < raw D sa nn (x j) n := FirstPositive.heat_pos D sa nn _ (nz j) _ (clock _).le
    have t := ((fade j).comp shift).eventually
      (gt_mem_nhds (show 0 < raw D sa nn (x j) n /(16*R^n) by positivity))
    filter_upwards [t] with b h
    change raw D sa nn (x j) (n+2*b) / R^(n+2*b) < _ at h
    rw [pow_add,show R^(2*b) = (R^b)^2 by rw [← pow_mul,mul_comm 2 b]] at h
    have e : raw D sa nn (x j) (n+2*b) < (R^b/4)^2 * raw D sa nn (x j) n := by
      field_simp at h ⊢
      linarith only [h]
    exact (matched B D sa nn x z matchAt j (n+2*b)).eventually_lt
      ((matched B D sa nn x z matchAt j n).const_mul _) e
  have fin : ∀ᶠ b : ℕ in atTop, ∀ j ≤ n, ∀ᶠ i in resolution,
      arrival B (z j) (n+2*b) i < (R^b/4)^2 * arrival B (z j) n i :=
    (eventually_all_finite (Set.finite_Iic n)).mpr fun j _ => fixed j
  obtain ⟨b,bp,h⟩ := ((eventually_gt_atTop 0).and fin).exists
  refine ⟨b,bp,?_⟩
  have e : ∀ᶠ i in resolution, ∀ j ≤ n,
      arrival B (z j) (n+2*b) i < (R^b/4)^2 * arrival B (z j) n i :=
    (eventually_all_finite (Set.finite_Iic n)).mpr h
  filter_upwards [e] with i u
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [previous_norm,mul_pow,base]
  exact (u _ (enters B z i n)).le

include nz matchAt in
theorem sharp_miss {m : ℝ} (hm : 0 < m) (high : q m < edge F)
    (fade : Fades D sa nn x (edge F)) :
    ∀ᶠ j in atTop, ∀ᶠ n in atTop, ∀ᶠ i in resolution, ¬ can B z (2*m) i j n := by
  let R := edge F
  have pos : 0 < R := edge_pos D sa nn x nz
  have cap : R ≤ 1 := ceiling (fun i => shape D sa nn (x i))
  let e := (R-q m)/4
  have he : 0 < e := div_pos (sub_pos.mpr high) (by norm_num)
  have room : q m < R-2*e := by unfold e R;linarith
  have a := late_edge B D sa nn x nz z matchAt he
  filter_upwards [a] with j hj
  obtain ⟨b,hb,cold⟩ := old_fades B D sa nn x nz z matchAt pos fade j
  have u : 0 < (b:ℝ) := by exact_mod_cast hb
  let d := R^b/4/(b:ℝ)
  have hd : 0 < d := by unfold d;positivity
  have budget : (b:ℝ)*d ≤ R^b/4 := (mul_div_cancel₀ _ u.ne').le
  filter_upwards [a,late_edge B D sa nn x nz z matchAt hd] with n hn near
  filter_upwards [hj,hn,near,cold] with i l r h c
  exact miss B z i he hm room l r (separate B i b pos cap c budget h.2.le)

include nz matchAt in
theorem transfer (start : ℕ) {m : ℝ} (hm : 0 < m) (test : pairs B z start (2*m))
    (fade : Fades D sa nn x (edge F)) :
    edge F ≤ q m := by
  by_contra! high
  obtain ⟨j,hj,tail⟩ := ((eventually_ge_atTop start).and
    (sharp_miss B D sa nn x nz z matchAt hm high fade)).exists
  obtain ⟨n,hn,miss⟩ := ((eventually_gt_atTop j).and tail).exists
  exact test _ hj _ hn miss

#print axioms edge_pos
#print axioms old_fades
#print axioms sharp_miss
#print axioms transfer
end SecondVoice
