import SharpReading
open Filter Real YM.PhysicalTime YM.Wilson TurnBack
open scoped Topology InnerProductSpace
noncomputable section
namespace LastSignal
open LongClock

/-- Position for a two-unit window starting at 2(n+1). -/
def index (a : ℝ) (n : ℕ) := 2*(n+1)*k a

theorem jumps (a : ℝ) (n : ℕ) : index a (n+1) = index a n + 2*k a := by
  unfold index
  ring

theorem reverse_steps (c : ℕ → ℝ) (pos : ∀ n, 0 ≤ c n)
    (cv : ∀ n, c (n+1)^2 ≤ c n*c (n+2)) {N : ℕ} {b : ℝ} (p : 0 < b)
    (late : b*c N < c (N+1)) (l : ℕ) : b^l*c N ≤ c (N+l) := by
  induction l with
  | zero => simp
  | succ d ih =>
    have high : b * c (N+d) < c (N+d+1) := by
      by_contra! low
      exact late.not_ge (PairedRate.half_chain c pos cv p low N (by omega))
    rw [pow_succ',mul_assoc]
    exact (mul_le_mul_of_nonneg_left ih p.le).trans high.le

theorem window {a m : ℝ} (ha : 0 < a) (hm : 0 < m) :
    q (m*(1+a)) ≤ exp (-m*a)^(2*k a) ∧ exp (-m*a)^(2*k a) ≤ q m := by
  have low := (div_le_iff₀ ha).mp (Nat.le_ceil (1/a))
  have high := Nat.ceil_lt_add_one (div_nonneg zero_le_one ha.le)
  have u : (k a:ℝ)*a ≤ 1+a := by
    unfold k
    have v := mul_le_mul_of_nonneg_right high.le ha.le
    rwa [add_mul,div_mul_cancel₀ _ ha.ne',one_mul] at v
  change 1 ≤ (k a:ℝ)*a at low
  simp only [q,← exp_nat_mul,exp_le_exp]
  push_cast
  constructor <;> linarith only [mul_le_mul_of_nonneg_left u hm.le,
    mul_le_mul_of_nonneg_left low hm.le]

/-- A tick after the middle sample controls one of the two adjacent windows. -/
theorem bracket {a m : ℝ} (ha : 0 < a) (hm : 0 < m) (n : ℕ)
    (c : ℕ → ℝ) (pos : ∀ j, 0 ≤ c j) (cv : ∀ j, c (j+1)^2 ≤ c j*c (j+2)) :
    (c (index a (n+1)+1) ≤ exp (-m*a)*c (index a (n+1)) →
      c (index a (n+1)) ≤ q m*c (index a n)) ∧
    (exp (-m*a)*c (index a (n+1)) < c (index a (n+1)+1) →
      q (m*(1+a))*c (index a (n+1)) ≤ c (index a (n+2))) := by
  constructor
  · intro step
    have chain := PairedRate.half_chain c pos cv (exp_pos _) step
    have t := TurnBack.consecutive _ _ (exp_pos _) chain (index a n) (index a (n+1))
      (by rw [jumps];omega) (Nat.le_succ _)
    apply t.trans
    rw [jumps,Nat.add_sub_cancel_left,mul_comm]
    exact mul_le_mul_of_nonneg_right (window ha hm).2 (pos _)
  · intro late
    rw [jumps a (n+1)]
    exact (mul_le_mul_of_nonneg_right (window ha hm).1 (pos _)).trans
      (reverse_steps c pos cv (exp_pos _) late _)

theorem paired {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (T : H →L[ℂ] H) (z : H) {a : ℝ} (ha : 0 < a)
    (phys : ∃ ω : H, ∃ D : H →ₗ.[ℂ] H, VacuumHamiltonian T a ω D)
    (n : ℕ) : returnAt T z (n+1)^2 ≤ returnAt T z n * returnAt T z (n+2) := by
  obtain ⟨ω,Ham,sa,nn,_,_,eq,_⟩ := phys
  have law := ShortTime.heat_law Ham sa nn
  have h : 0 ≤ a/2 := by positivity
  apply TurnBack.convex T z (heatFlow Ham sa nn (a/2)) (law.sym _ h) _ n
  ext v : 1
  rw [pow_two,mul_apply_eq_comp,← law.flow.add_apply _ h _ h,add_halves,eq]

#print axioms jumps
#print axioms reverse_steps
#print axioms window
#print axioms bracket
#print axioms paired
end LastSignal

