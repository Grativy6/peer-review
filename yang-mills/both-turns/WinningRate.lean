import NaturalRadius
/-!
A positive rate independent of mesh and volume for all rounds through
a specified horizon. The constant may deteriorate with the horizon.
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


theorem linear {s : ℝ} (p : 0 ≤ s) (u : s ≤ 1) :
    s ≤ 2*(1-exp (-s)) := by
  have e := Real.add_one_le_exp s
  rw [Real.exp_neg]
  have b := mul_le_mul_of_nonneg_right e (show 0 ≤ 2-s by linarith)
  have r : 2*(exp s)⁻¹ ≤ 2-s := by
    rw [← div_eq_mul_inv,div_le_iff₀ (exp_pos _)]
    linarith only [b,mul_nonneg p (sub_nonneg.mpr u)]
  linarith only [r]

theorem raw_chosen (i : ℕ × ℕ) (n : ℕ) :
    ‖chosen B z i n‖^2 = arrival B (champion B z i n) (n+1) i := by
  have sym := (ProbeBridge.symm_norm _ _ _ (B.spacing_pos (cell i)) (B.physical (cell i))).1
  rw [arrival,index,mul_assoc,TurnBack.twice _ _ sym]
  rfl

include matchAt nz in
theorem live_at (n : ℕ) : ∀ᶠ i in resolution, 0 < ‖chosen B z i n‖^2 := by
  have f (j : ℕ) : ∀ᶠ i in resolution, 0 < arrival B (z j) (n+1) i :=
    (matched B D sa nn x z matchAt j (n+1)).eventually
      (lt_mem_nhds (FirstPositive.heat_pos D sa nn _ (nz j) _ (clock _).le))
  filter_upwards [candidates B z (p:=fun j i => 0 < arrival B (z j) (n+1) i) f n] with i h
  rw [raw_chosen]
  exact h

include unique total nz matchAt in
theorem positive_window (N : ℕ) :
    let t := rate F N / 2
    0 < t ∧ ∀ᶠ depth : ℕ in atTop, ∀ᶠ volume : ℕ in atTop, ∀ n ≤ N,
      let i := (depth,volume)
      0 < t * mesh A i * ‖chosen B z i n‖^2 ∧
      t * mesh A i * ‖chosen B z i n‖^2 ≤ measured B z i n := by
  intro t
  have hr := (finite_window B D sa nn x Ω unique total nz z matchAt N).1
  have ht : 0 < t := half_pos hr
  have h := threshold B D sa nn x nz z matchAt N ht (half_lt_self hr)
  have p : ∀ᶠ i in resolution, ∀ n ≤ N, 0 < ‖chosen B z i n‖^2 :=
    (eventually_all_finite (Set.finite_Iic N)).mpr fun n _ =>
      live_at B D sa nn x nz z matchAt n
  have low : ∀ᶠ i in resolution, t*mesh A i < 1 :=
    ((mesh_zero A).const_mul t).eventually (gt_mem_nhds (by simp))
  refine ⟨ht,(nested (fun i => ∀ n ≤ N, 0 < t*mesh A i*‖chosen B z i n‖^2 ∧
    t*mesh A i*‖chosen B z i n‖^2 ≤ measured B z i n)).mp ?_⟩
  filter_upwards [h,p,low] with i bound pos small
  intro n hn
  have k : 0 < t*mesh A i := mul_pos ht (B.spacing_pos (cell i))
  have e := linear k.le small.le
  rw [← neg_mul] at e
  exact ⟨mul_pos k (pos n hn),(mul_le_mul_of_nonneg_right e (pos n hn).le).trans (bound n hn)⟩

def OneTurn (d : ℝ) (i : ℕ × ℕ) (n : ℕ) :=
  ∃ (e : Edge i) (g : SU 2), Size π₂ g (radius (beta u i)) ∧
    d*mesh A i*‖chosen B z i n‖^2 ≤ changeAt B z i n (liftEdge e g)^2
def earned (d : ℝ) := d/(2*(1+exp 1)^2)

theorem from_turn {d : ℝ} (i : ℕ × ℕ) (n : ℕ) (response : OneTurn B z d i n) :
    Here B z i n (earned d) := by
  obtain ⟨e,g,ok,resp⟩ := response
  have jump := resp.trans (natural B z i n e g ok)
  let m := earned d
  have eq : 2*m*(1+exp 1)^2 = d := by unfold m earned;field_simp
  have u : 2*m*mesh A i*‖chosen B z i n‖^2 ≤ measured B z i n := by
    apply le_of_mul_le_mul_left _ (show 0 < (1+exp 1)^2 by positivity)
    rw [← eq] at jump
    linarith only [jump]
  apply le_trans _ u
  exact mul_le_mul_of_nonneg_right (by linarith only [Real.add_one_le_exp (-m*mesh A i)])
    (sq_nonneg _)

include unit inv total nz matchAt in
theorem one_turn_suffices {d : ℝ} (hd : 0 < d) (success : Cofinal resolution (OneTurn B z d)) :
    ContinuumSpectralConclusion D sa S Ω (earned d) := by
  apply cofinal_suffices B D sa nn x Ω unit inv total nz z matchAt
    (show 0 < earned d by unfold earned; positivity)
  intro N
  apply (success N).mono
  rintro i ⟨n,hn,h⟩
  exact ⟨n,hn,from_turn B z i n h⟩

#print axioms linear
#print axioms raw_chosen
#print axioms live_at
#print axioms positive_window
#print axioms from_turn
#print axioms one_turn_suffices
end BothTurns
