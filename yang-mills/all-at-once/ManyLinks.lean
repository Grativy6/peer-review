import AnyPartner
/-!
Uniform late-time consequence of a one-slice bound on one winner.
The contrapositive quantifies over all grids and all sufficiently late
rounds together on each sufficiently fine and large lattice.
-/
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



def power (i : ℕ × ℕ) (n : ℕ) (p : Grid i (beta u i)) :=
  combined B i p (profile B z i n)

def bright (i : ℕ × ℕ) (n : ℕ) (d : ℝ) :=
  0 < ‖chosen B z i n‖ ∧ ∃ p, d * mesh A i * ‖chosen B z i n‖^2 ≤ power B z i n p

def unitRate (d : ℝ) := d/(8*AllAtOnce.price)

theorem unit_positive {d : ℝ} (hd : 0 < d) : 0 < unitRate d :=
  div_pos hd (mul_pos (by norm_num) price_pos)

theorem pays_now (i : ℕ × ℕ) (n : ℕ) {d : ℝ} (h : bright B z i n d) :
    Here B z i n (unitRate d) := by
  obtain ⟨_,p,bd⟩ := h
  let y := chosen B z i n
  let T := LongClock.trans B i
  let m := unitRate d
  have eq : 8*AllAtOnce.price*m = d := by
    unfold m unitRate;exact mul_div_cancel₀ _ (mul_pos (by norm_num) price_pos).ne'
  have a : ‖T y‖^2 ≤ (1-2*m*mesh A i)*‖y‖^2 := by
    have b := bd.trans (whole_slice B i p (profile_eq B z i n))
    rw [← eq] at b
    change 8*AllAtOnce.price*m*mesh A i*‖y‖^2 ≤
      4*AllAtOnce.price*(‖y‖^2-‖T y‖^2) at b
    apply le_of_mul_le_mul_left _ price_pos
    linarith only [b]
  have t : ‖T y‖ ≤ exp (-m*mesh A i)*‖y‖ := by
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    rw [mul_pow,sq (exp _),← Real.exp_add]
    apply a.trans
    exact mul_le_mul_of_nonneg_right (by
      linarith only [Real.add_one_le_exp (-m*mesh A i + -m*mesh A i)]) (sq_nonneg _)
  apply (detect_iff B _ _ _ _).mpr
  exact ((Complex.re_le_norm _).trans ((norm_inner_le_norm y (T y)).trans
    (mul_le_mul_of_nonneg_left t (norm_nonneg _)))).trans_eq (by ring)

include unit inv total nz matchAt in
theorem winner_estimate {d : ℝ} (hd : 0 < d)
    (hits : Cofinal resolution (fun i n => bright B z i n d)) :
    ContinuumSpectralConclusion D sa S Ω (unitRate d) := by
  apply cofinal_suffices B D sa nn x Ω unit inv total nz z matchAt (unit_positive hd)
  intro N
  apply (hits N).mono
  rintro i ⟨n,hn,h⟩
  exact ⟨n,hn,pays_now B z i n h⟩

include unit inv total nz matchAt in
theorem silent (no : ¬ ∃ m : ℝ, 0 < m ∧ ContinuumSpectralConclusion D sa S Ω m)
    {d : ℝ} (hd : 0 < d) :
    ∃ N, ∀ᶠ i in resolution, ∀ n ≥ N, ∀ p,
      power B z i n p < d * mesh A i * ‖chosen B z i n‖^2 := by
  have pos := unit_positive hd
  obtain ⟨N,none⟩ := obstruction B D sa nn x Ω unit inv total nz z matchAt pos
    (fun h => no ⟨_,pos,h⟩)
  refine ⟨N,none.mono ?_⟩
  intro i h n hn p
  have live : 0 < ‖chosen B z i n‖ := by
    apply norm_pos_iff.mpr
    intro e
    apply h n hn
    change 2*(1-exp _)*‖chosen B z i n‖^2 ≤ measured B z i n
    rw [e,norm_zero,zero_pow (by decide : 2 ≠ 0),mul_zero]
    exact sq_nonneg _
  exact lt_of_not_ge fun cmp => h n hn (pays_now B z i n ⟨live,p,cmp⟩)

#print axioms unit_positive
#print axioms pays_now
#print axioms winner_estimate
#print axioms silent
end AllAtOnce
