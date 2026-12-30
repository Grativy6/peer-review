import Windows
/-! A good normalized observation at any later tick also pays at the first block. -/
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


theorem credit {v : series i} (nz : v ≠ 0) (t : ℕ)
    (p : Plan i (beta u i)) {ψ : C(Config i,ℂ)}
    (id : Represents B i (((LongClock.trans B i)^t) v) ψ) {d : ℝ}
    (hit : d*‖((LongClock.trans B i)^t) v‖^2 ≤ RareResponse.reading B i p ψ) :
    ‖LongClock.trans B i v‖^2 ≤ (1-d/(4*AllAtOnce.price))*‖v‖^2 := by
  let T := LongClock.trans B i
  have pos (k) : 0 < lengthSq T v k := by
    simpa only [stride,pow_one] using live B nz 1 k
  have ss : ∀ x y, inner ℂ (T x) y = inner ℂ x (T y) := by
    simpa only [stride,pow_one] using selfadj B i 1
  let c := ‖T v‖^2 / ‖v‖^2
  have first : lengthSq T v 0 * c ≤ lengthSq T v 1 := by
    simp only [lengthSq,pow_zero,one_apply_eq_self,pow_one,c]
    rw [mul_div_cancel₀ _ (pow_ne_zero 2 (norm_ne_zero_iff.mpr nz))]
  have hp : 0 < 4*AllAtOnce.price := by have := price_pos; positivity
  have pay : d * lengthSq T v t ≤ 4*AllAtOnce.price*(lengthSq T v t-lengthSq T v (t+1)) := by
    unfold lengthSq
    rw [pow_succ' T t,mul_apply_eq_comp]
    exact hit.trans (RareResponse.bounded B p id)
  have cap := back _ pos (curve T ss v) first hp t pay
  have h : c ≤ 1-d/(4*AllAtOnce.price) := by
    have h₁ := (div_le_iff₀ hp).mpr (show d ≤ (1-c)*(4*AllAtOnce.price) by linarith only [cap])
    linarith only [h₁]
  exact (div_le_iff₀ (sq_pos_of_pos (norm_pos_iff.mpr nz))).mp h

variable (z : ℕ → ∀ i, series i)
def Delayed (i : ℕ × ℕ) (j n : ℕ) (d : ℝ) :=
  ∃ v ∈ Submodule.span ℂ ({wait B i 1 (chosen B z i j),wait B i 1 (chosen B z i n)}: Set (series i)),
    v ≠ 0 ∧ ∃ (t : ℕ) (ψ : C(Config i,ℂ)) (p : Plan i (beta u i)),
      Represents B i (((LongClock.trans B i)^t) v) ψ ∧
      d*mesh A i*‖((LongClock.trans B i)^t) v‖^2 ≤ RareResponse.reading B i p ψ

theorem delayed_pair {j n : ℕ} {d : ℝ} (hd : 0 < d) (test : Delayed B z i j n d) :
    area2 (wait B i 1 (chosen B z i j)) (wait B i 1 (chosen B z i n)) ≤
      q (rateOf d)^2 * startArea B z i j n := by
  obtain ⟨v,mem,nz,t,ψ,p,id,ok⟩ := test
  have k₀ : 1 ≤ (k (mesh A i):ℝ)*mesh A i :=
    (div_le_iff₀ (B.spacing_pos (cell i))).mp (Nat.le_ceil _)
  apply (area_back B i _ _ v mem nz (credit B nz t p id ok)).trans
  apply mul_le_mul_of_nonneg_right _ (area_nn _ _)
  simp only [q,← Real.exp_nat_mul,Real.exp_le_exp]
  push_cast
  unfold rateOf
  have hp := price_pos
  field_simp
  linarith only [k₀]

#print axioms credit
#print axioms delayed_pair
end AfterStep
