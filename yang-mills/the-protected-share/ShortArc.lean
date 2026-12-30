import Arc
import GuardPrice
/-! Follow a permitted small rotation along its own one-link orbit.
The global width and the one-step curvature have different roles. -/
open MeasureTheory ProbabilityTheory Filter YM.Blocking YM.OperatorForm YM.PhysicalTime
  YM.Wilson YM.Wilson.TorusProbe YM.Marginal YM.Flux YM.Variational135
  Refresh TurnBack AllAtOnce OrchardDirection
open scoped ProbabilityTheory InnerProductSpace ComplexOrder Topology Classical
noncomputable section
open Pool RareResponse
open SiteFloor
open AfterStep Separate
open Listening
namespace Guard
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 500000
open SecondVoice StandingRoom BothTurns LastSignal LongClock YM.Mosco
attribute [local instance] LongClock.full
variable {u : ℕ → ℝ} {A : ℝ} (B : Family u A)
variable {i : ℕ × ℕ}
local notation "π₂" => defining 2
local notation "ν" => BothTurns.law i
local notation "μ₂" => suHaar 2
local notation "hπ₂" => MatrixFamily.rep_continuous (definingFamily 2)
local notation "kernelB" => slabKernel π₂ hπ₂ (beta u i)
  (torusPotential π₂ hπ₂ (YM.Variational135.side (cell i)) (beta u i) false)

theorem bend_small (j : Edge i) (g : SU 2) (small : g ∈ allowed u i) (x : Config i) :
    (wave B i x).re ^ 2 ≤ Real.exp (1) *
      (wave B i (AllAtOnce.turn j g * x)).re * (wave B i ((AllAtOnce.turn j g)⁻¹*x)).re := by
  have ok : Allows π₂ (AllAtOnce.turn j g) (BothTurns.single j (radius (beta u i))) := by
    intro l
    by_cases e : l=j
    · subst l
      simp only [AllAtOnce.turn,Function.update_self,BothTurns.single,ite_true]
      exact ⟨(radius_exact (B.coupling_pos _)).1.le,small⟩
    · simp [AllAtOnce.turn,BothTurns.single,e,Size]
  have bd : beta u i * (BothTurns.energy (BothTurns.single j (radius (beta u i)))+faces (BothTurns.single j (radius (beta u i)))/2)
      ≤ 1 := by
    rw [single_energy,single_faces (side_ge (cell i))]
    have d : 3 * beta u i * (radius (beta u i))^2 = 1 := (radius_exact (B.coupling_pos _)).2
    linarith only [d]
  have kp : ∀ x y, 0 < kernelB x y := slab_kernel_pos _ _ _ _
  let R := kernelOperator ν kernelB
  have rp : 0 < ‖R‖ := norm_pos_iff.mpr (kernel_operator_ne_zero ν kernelB kp)
  let J := ContinuousMap.toLp (E:=ℂ) 2 ν ℂ
  have eig : R (J (wave B i)) = (‖R‖:ℂ) • J (wave B i) :=
    (normalized_fixed_iff _ rp _).mp (B.d (cell i)).vac
  have row := ground_row ν kernelB (wave B i) ‖R‖ kp eig
  exact BothTurns.vacuum ν kernelB (wave B i) kp (B.d (cell i)).pos rp row (Real.exp_pos _)
    (curvature π₂ (BothTurns.single j (radius (beta u i))) hπ₂ (B.coupling_pos (cell i)) ok bd x)


def factor (u : ℕ → ℝ) (i : ℕ × ℕ) (k : ℕ) :=
  Real.exp (24*beta u i / (k:ℝ) + k - 1)

include B in
theorem factor_ge (i : ℕ × ℕ) {k : ℕ} (hk : 0 < k) : 1 ≤ factor u i k := by
  apply Real.one_le_exp
  have kk : 1 ≤ (k:ℝ) := by exact_mod_cast (show 1 ≤ k from hk)
  have pp : 0 < beta u i := B.coupling_pos _
  linarith only [kk,show 0 ≤ 24*beta u i/(k:ℝ) by positivity]

theorem arc_weight (j : Edge i) (g : SU 2) (gs : g ∈ allowed u i) (x : Config i)
    {k : ℕ} (hk : 0 < k) :
    weight (wave B i) ((AllAtOnce.turn j g)⁻¹*x) ≤ factor u i k * weight (wave B i) x := by
  let h := AllAtOnce.turn j g
  let z := fun t : ℕ => (h⁻¹)^t * x
  let p := fun t => weight (wave B i) (z t)
  have zero : z 0 = x := by simp [z]
  have step (t) : z (t+1) = h⁻¹ * z t := by unfold z;rw [pow_succ',mul_assoc]
  have bend (t) : p (t+1)^2 ≤ Real.exp 2 * p t * p (t+2) := by
    have q := bend_small B j g gs (z (t+1))
    change (wave B i (z (t+1))).re^2 ≤ Real.exp 1 *
      (wave B i (h*z (t+1))).re * (wave B i (h⁻¹*z (t+1))).re at q
    rw [← step (t+1),show h*z (t+1) = z t by rw [step,mul_inv_cancel_left]] at q
    have e := pow_le_pow_left₀ (sq_nonneg _) q 2
    rw [mul_pow,mul_pow,← Real.exp_nat_mul] at e
    norm_num at e
    exact e
  have width (t) : p t ≤ Real.exp (24*beta u i)*p 0 := by
    have eq : (h⁻¹)^t = AllAtOnce.turn j ((g⁻¹)^t) := by
      funext l
      by_cases e : l=j <;> simp [h,AllAtOnce.turn,e]
    unfold p
    rw [zero,show z t = AllAtOnce.turn j ((g⁻¹)^t)*x by unfold z;rw [eq]]
    exact one_link B j _ x
  have le := Guard.density p (24*beta u i) (fun t => wpos _ _ ((B.d (cell i)).pos _)) bend width k hk
  unfold p at le
  rw [step 0,zero] at le
  exact le

theorem toll_small {k : ℕ} (hk : 0 < k) (p : Plan i (beta u i)) (r : Rows i) (j : Edge i) :
    toll B p r j ≤ factor u i k * rowMass B r j := by
  let h := AllAtOnce.turn j (p.rot j)
  let w := weight (wave B i)
  have cw := wc (wave B i)
  have upper (x) : w (h⁻¹*x) ≤ factor u i k * w x := by
    exact arc_weight B j (p.rot j) (p.small j) x hk
  unfold Listening.toll rowMass readingSize
  rw [div_le_iff₀ price_pos,← integral_const_mul,← integral_mul_const]
  apply integral_mono (int ν (by unfold costWeight; fun_prop)) (int ν (by fun_prop))
  intro x
  change costWeight w h (Real.exp 1) x * (r j x)^2 ≤
    factor u i k * (w x * (r j x)^2) * AllAtOnce.price
  have b := shift_price (Real.exp_pos 1).le (factor_ge B i hk)
    (show 0 ≤ w x from (wpos _ _ ((B.d (cell i)).pos x)).le) (upper x)
  unfold costWeight AllAtOnce.price
  linarith only [mul_le_mul_of_nonneg_right b (show 0 ≤ (1+Real.exp 1)*(r j x)^2 by positivity)]


#print axioms bend_small
#print axioms factor_ge
#print axioms arc_weight
#print axioms toll_small
end Guard
