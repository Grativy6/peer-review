import Trajectory
/-! Uniform in volume. Compare the ground density when exactly one link changes.
Use the ground row and the opposite-turn curvature estimate from Both Turns. -/
open MeasureTheory ProbabilityTheory Filter YM.Blocking YM.OperatorForm YM.PhysicalTime
  YM.Wilson YM.Wilson.TorusProbe YM.Marginal YM.Flux YM.Variational135
  Refresh TurnBack AllAtOnce OrchardDirection
open scoped ProbabilityTheory InnerProductSpace ComplexOrder Topology Classical
noncomputable section
open Pool RareResponse
open SiteFloor
namespace AfterStep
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
local notation "K" => slabKernel π₂ hπ₂ (beta u i)
  (torusPotential π₂ hπ₂ (YM.Variational135.side (cell i)) (beta u i) false)

theorem all_sizes (g : SU 2) : Size π₂ g 2 := by
  intro x
  exact (norm_sub_le _ _).trans (by rw [LinearIsometryEquiv.norm_map, two_mul])

theorem bend_link (j : Edge i) (g : SU 2) (x : Config i) :
    (wave B i x).re ^ 2 ≤ Real.exp (12*beta u i) *
      (wave B i (AllAtOnce.turn j g * x)).re * (wave B i ((AllAtOnce.turn j g)⁻¹*x)).re := by
  have ok : Allows π₂ (AllAtOnce.turn j g) (BothTurns.single j 2) := by
    intro l
    by_cases e : l=j
    · subst l
      simp only [AllAtOnce.turn,Function.update_self,BothTurns.single,ite_true]
      exact ⟨by norm_num,all_sizes g⟩
    · simp [AllAtOnce.turn,BothTurns.single,e,Size]
  have bd : beta u i * (BothTurns.energy (BothTurns.single j 2)+faces (BothTurns.single j 2)/2)
      ≤ 12*beta u i := by
    rw [single_energy,single_faces (side_ge (cell i))]
    exact le_of_eq (by ring)
  have kp : ∀ x y, 0 < K x y := slab_kernel_pos _ _ _ _
  let R := kernelOperator ν K
  have rp : 0 < ‖R‖ := norm_pos_iff.mpr (kernel_operator_ne_zero ν K kp)
  let J := ContinuousMap.toLp (E:=ℂ) 2 ν ℂ
  have eig : R (J (wave B i)) = (‖R‖:ℂ) • J (wave B i) :=
    (normalized_fixed_iff _ rp _).mp (B.d (cell i)).vac
  have row := ground_row ν K (wave B i) ‖R‖ kp eig
  exact BothTurns.vacuum ν K (wave B i) kp (B.d (cell i)).pos rp row (Real.exp_pos _)
    (curvature π₂ (BothTurns.single j 2) hπ₂ (B.coupling_pos (cell i)) ok bd x)

theorem one_link (j : Edge i) (g : SU 2) (x : Config i) :
    weight (wave B i) (AllAtOnce.turn j g*x) ≤
      Real.exp (24*beta u i) * weight (wave B i) x := by
  let f := fun z : SU 2 => (wave B i (AllAtOnce.turn j z*x)).re
  have ct : Continuous (AllAtOnce.turn j : SU 2 → Config i) := by
    apply continuous_pi
    intro k
    by_cases e : k=j <;> simp [AllAtOnce.turn,e,continuous_const,continuous_id']
  have cf : Continuous f := Complex.continuous_re.comp
    ((wave B i).continuous.comp (ct.mul continuous_const))
  obtain ⟨z,_,best⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty cf.continuousOn
  have top (k) : f k ≤ f z := best (Set.mem_univ k)
  have p (y) := (Complex.pos_iff.mp ((B.d (cell i)).pos y)).1
  have a : 0 < f z := p _
  have sq : AllAtOnce.turn j z * AllAtOnce.turn j z = AllAtOnce.turn j (z*z) := by
    funext k
    by_cases e : k=j <;> simp [AllAtOnce.turn,e]
  have h := bend_link B j z (AllAtOnce.turn j z*x)
  rw [← mul_assoc (AllAtOnce.turn j z),sq,inv_mul_cancel_left] at h
  have t : f z ≤ Real.exp (12*beta u i)*(wave B i x).re := by
    apply le_of_mul_le_mul_left _ a
    rw [← pow_two]
    exact h.trans ((mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (top (z*z)) (Real.exp_pos _).le) (p x).le).trans_eq (by ring))
  have le := pow_le_pow_left₀ (show 0 ≤ f g from (p _).le) ((top g).trans t) 2
  rw [mul_pow, ← Real.exp_nat_mul, show ((2:ℕ):ℝ)*(12*beta u i) = 24*beta u i by push_cast; ring] at le
  exact le

#print axioms all_sizes
#print axioms bend_link
#print axioms one_link
end AfterStep
