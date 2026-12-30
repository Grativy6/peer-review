import Torus
/-! The normalization keeps the old projected response below the new one. -/
open MeasureTheory AllAtOnce BothTurns Pool
open scoped ComplexOrder
noncomputable section
namespace RareResponse

variable {X : Type*} [Group X] [TopologicalSpace X] [IsTopologicalGroup X]
    [CompactSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
    (μ : Measure X) [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]
    (Ω : C(X,ℂ)) (op : ∀ x, 0 < Ω x)
    (unit : (∫ x, weight Ω x ∂μ) = 1)

include op unit in
theorem stronger (h : X) (s : Set X) (F : C(X,ℂ)) :
    visible μ Ω h s F ≤ AllAtOnce.price * value μ Ω (Real.exp 1) h s F := by
  let C := Real.exp 1
  have pc : 0 < C := Real.exp_pos _
  have cw := wc Ω
  have cq : Continuous (costWeight (weight Ω) h C) := by unfold costWeight; fun_prop
  have pq (x) : 0 < costWeight (weight Ω) h C x :=
    mul_pos (by positivity) (add_pos (wpos Ω x (op x)) (mul_pos pc (wpos Ω _ (op _))))
  have total : (∫ x, costWeight (weight Ω) h C x ∂μ) = AllAtOnce.price := by
    have cc : Continuous (fun x => C * weight Ω (h⁻¹*x)) := by fun_prop
    unfold costWeight
    rw [integral_const_mul,integral_add (int μ cw) (int μ cc),integral_const_mul,
      integral_mul_left_eq_self,unit]
    unfold AllAtOnce.price C
    ring
  have each {l : X → ℝ} (cl : Continuous l) :
      mass μ s (Pool.diff Ω h l) ^ 2 ≤ AllAtOnce.price * rowValue μ Ω C h s l := by
    have cg : Continuous (Pool.diff Ω h l) := by unfold Pool.diff; fun_prop
    rw [mul_comm,← total]
    exact dominates μ s cq pq cg
  unfold visible value
  rw [mul_add]
  exact add_le_add (each (by fun_prop)) (each (by fun_prop))
#print axioms stronger
end RareResponse
open MeasureTheory ProbabilityTheory Filter YM.Blocking YM.OperatorForm YM.PhysicalTime
  YM.Wilson YM.Wilson.TorusProbe YM.Marginal YM.Flux YM.Variational135
  Refresh TurnBack AllAtOnce OrchardDirection
open scoped ProbabilityTheory InnerProductSpace ComplexOrder Topology Classical
noncomputable section
open Pool
namespace RareResponse
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 500000
open SecondVoice StandingRoom BothTurns LastSignal LongClock YM.Mosco
attribute [local instance] LongClock.full
variable {u : ℕ → ℝ} {A : ℝ} (B : Family u A)

variable {i : ℕ × ℕ}

def reading (i : ℕ × ℕ) (p : Plan i (beta u i)) (F : C(Config i,ℂ)) :=
  AllAtOnce.price * (∑ j : Edge i, value (BothTurns.law i) (wave B i) (Real.exp 1)
    (AllAtOnce.turn j (p.rot j)) (p.turns j) F)

theorem improves (p : Plan i (beta u i)) (F : C(Config i,ℂ)) :
    strength B i p F ≤ reading B i p F := by
  unfold reading
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  exact stronger _ _ (B.d (cell i)).pos
    (unit_weight _ _ (B.d (cell i)).pos (B.d (cell i)).unit) _ _ _

theorem bounded (p : Plan i (beta u i)) {v : series i} {F : C(Config i,ℂ)}
    (id : Represents B i v F) :
    reading B i p F ≤ 4*AllAtOnce.price*(‖v‖^2 - ‖LongClock.trans B i v‖^2) := by
  rw [mul_comm 4, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ price_pos.le
  apply four_value (suHaar 2) (defining 2) (MatrixFamily.rep_continuous (definingFamily 2))
    (B.coupling_pos (cell i)) (B.d (cell i)) _ (B.step (cell i)) (side_ge (cell i))
    p.even p.rot p.turns _ p.small v F id
  intro j k ne same
  rcases p.cover j k ne same with t|t
  · exact Or.inr ⟨k,t,rfl⟩
  · exact Or.inl ⟨j,t,rfl⟩

theorem area (x y v : series i)
    (mem : v ∈ Submodule.span ℂ ({wait B i 1 x,wait B i 1 y}: Set (series i)))
    (nz : v ≠ 0) (p : Plan i (beta u i)) {F : C(Config i,ℂ)} (id : Represents B i v F) :
    area2 (wait B i 1 x) (wait B i 1 y) ≤
      Real.exp (-(k (mesh A i):ℝ)*(reading B i p F/(4*AllAtOnce.price*‖v‖^2)))*area2 x y := by
  rw [neg_mul,← mul_neg,Real.exp_nat_mul]
  apply area_back B i x y v mem nz
  let d := reading B i p F/(4*AllAtOnce.price*‖v‖^2)
  have paid : 4*d*AllAtOnce.price*‖v‖^2 = reading B i p F := by
    have hp := price_pos
    have hv := norm_pos_iff.mpr nz
    unfold d
    field_simp
  change ‖LongClock.trans B i v‖^2 ≤ (1-d)*‖v‖^2
  apply le_of_mul_le_mul_left _ price_pos
  linarith only [paid,bounded B p id]

#print axioms improves
#print axioms bounded
#print axioms area
end RareResponse
