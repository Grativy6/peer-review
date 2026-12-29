import SharpPrice
import TwoOrders
/-! Exact control in two modes. One block retains half the active
return and all of the vacuum return. -/
open Filter
open scoped Topology
noncomputable section
namespace StandingRoom.Dial

def active (n : ℕ) := (1/2:ℝ)^n
def dust (d : ℕ) := active d ^ 2
def traceAt (d n : ℕ) := active n + dust d
def passes (u : ℕ → ℝ) (n : ℕ) := u (n+1) ≤ (3/4)*u n

theorem twice (d : ℕ) : dust d = active (2*d) := by
  unfold dust active
  rw [← pow_mul,Nat.mul_comm]

theorem pure (n : ℕ) : passes active n := by
  rw [passes,active,active,pow_succ]
  linarith only [show 0 < ((1:ℝ)/2)^n by positivity]

theorem boundary (d n : ℕ) :
    traceAt d (n+1) - (3/4)*traceAt d n = (active (2*d)-active n)/4 := by
  unfold traceAt
  rw [twice]
  unfold active
  rw [pow_succ]
  ring

theorem first_failure (d n : ℕ) : passes (traceAt d) n ↔ n ≤ 2*d := by
  have s : StrictAnti active := pow_right_strictAnti₀ (by norm_num) (by norm_num)
  rw [passes,← sub_nonpos,boundary,← s.le_iff_ge (a:=2*d) (b:=n)]
  constructor <;> intro h <;> linarith

theorem seventeen :
    (∀ n < 17, passes (traceAt 8) n) ∧
    traceAt 8 17 = 3/4 * traceAt 8 16 ∧
    ¬ passes (traceAt 8) 17 := by
  refine ⟨fun n hn => (first_failure 8 n).mpr (by omega),?_,mt (first_failure 8 17).mp (by decide)⟩
  exact sub_eq_zero.mp ((boundary 8 16).trans (by norm_num))

theorem vanishes (n : ℕ) : Tendsto (fun d => traceAt d n) atTop (𝓝 (active n)) := by
  have v : Tendsto active atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  simpa only [traceAt,dust,zero_pow (by decide : 2 ≠ 0),add_zero] using (v.pow 2).const_add (active n)

theorem corrected (d n : ℕ) : traceAt d n - dust d = active n :=
  add_sub_cancel_right _ _

#print axioms twice
#print axioms pure
#print axioms boundary
#print axioms first_failure
#print axioms seventeen
#print axioms vanishes
#print axioms corrected
end StandingRoom.Dial
