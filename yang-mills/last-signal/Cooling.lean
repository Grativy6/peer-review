import NoEscape
import ArmLimit
import MatchedSector
/-!
Positive-time normalization only. In the formulas below the
observation times are 2,4,6,... in one physical unit system.
-/
open Set Filter Real YM.PhysicalTime YM.OperatorForm YM.Mosco YM.LocalGap
open scoped Topology InnerProductSpace
noncomputable section
namespace LastSignal
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (D : H →ₗ.[ℂ] H) (sa : IsSelfAdjoint D)
    (nn : ∀ u : D.domain, 0 ≤ (inner ℂ u.val (D u)).re)
local notation "S" => heatFlow D sa nn

def time (n : ℕ) := 2*((n:ℝ)+1)
def q (m : ℝ) := (exp (-m))^2
def raw (v : H) (n : ℕ) := (inner ℂ v (S (time n) v)).re
def score (v : H) (n : ℕ) := raw D sa nn v n / (1+raw D sa nn v 0)

theorem clock (n : ℕ) : 0 < time n := by unfold time; positivity
theorem unbounded : Tendsto time atTop atTop := by
  apply tendsto_atTop_mono (f:=fun n : ℕ => (n:ℝ)) _ tendsto_natCast_atTop_atTop
  intro n
  unfold time
  linarith [Nat.cast_nonneg (α:=ℝ) n]

theorem q_pos (m : ℝ) : 0 < q m := by unfold q; positivity

theorem read (v : H) (n : ℕ) : raw D sa nn v n = ‖((S 1)^(n+1)) v‖^2 := by
  have law := ShortTime.heat_law D sa nn
  unfold raw
  rw [PhysicalCap.half law _ _ (clock n).le,law.unit,Nat.cast_succ,
    show time n/2 = (n:ℝ)+1 by unfold time;ring]

theorem raw_nn (v : H) (n : ℕ) : 0 ≤ raw D sa nn v n := by
  rw [read]
  exact sq_nonneg _

theorem base_pos (v : H) : 0 < 1+raw D sa nn v 0 :=
  add_pos_of_pos_of_nonneg zero_lt_one (raw_nn _ _ _ _ _)

theorem shape (v : H) : Shape (score D sa nn v) := by
  have law := ShortTime.heat_law D sa nn
  have p := base_pos D sa nn v
  refine ⟨?_,fun n => div_nonneg (raw_nn D sa nn v n) p.le,?_,?_⟩
  · unfold score
    exact (div_le_one p).mpr (by linarith)
  · apply antitone_nat_of_succ_le
    intro n
    apply div_le_div_of_nonneg_right _ p.le
    rw [read,read,pow_succ' (S 1) (n+1),mul_apply_eq_comp]
    exact pow_le_pow_left₀ (norm_nonneg _) (law.con _ zero_le_one _) 2
  · intro n
    have step : (S 1)^2=S 2 := by
      ext z : 1
      rw [pow_two,mul_apply_eq_comp,← law.flow.add_apply 1 zero_le_one 1 zero_le_one]
      norm_num
    have b := TurnBack.convex (S 2) v (S 1) (law.sym _ zero_le_one) step (n+1)
    simp only [fun j => TurnBack.moments (S 2) v (S 1) (law.sym _ zero_le_one) step j] at b
    unfold score
    rw [div_pow,div_mul_div_comm,← sq (1+raw D sa nn v 0)]
    apply div_le_div_of_nonneg_right _ (sq_nonneg _)
    rw [read,read,read]
    exact b

theorem cap_iff (v : H) (m : ℝ) :
    Caps (score D sa nn v) (q m) ↔
      ∀ n, raw D sa nn v (n+1) ≤ q m * raw D sa nn v n := by
  unfold Caps score
  simp_rw [← mul_div_assoc,div_le_div_iff_of_pos_right (base_pos D sa nn v)]

theorem individual (v : H) {m : ℝ} (hm : 0 < m)
    (cap : Caps (score D sa nn v) (q m)) (t : ℝ) (ht : 0 ≤ t) :
    diagonal D sa nn v t ≤ ‖v‖^2 * exp (-m*t) := by
  have law := ShortTime.heat_law D sa nn
  have b (n : ℕ) : raw D sa nn v n ≤ raw D sa nn v 0 * q m ^ n := by
    induction n with
    | zero => simp
    | succ n ih =>
      apply ((cap_iff D sa nn v m).mp cap n).trans
      apply (mul_le_mul_of_nonneg_left ih (q_pos _).le).trans_eq
      rw [pow_succ]
      ring
  have u : ‖S t v‖ ≤ exp (-m*t) * ‖v‖ := by
    apply norm_le_of_sampled_diagonal law.flow law.sym law.con m hm time
      (fun n => (clock n).le) unbounded v _ t ht
    refine ⟨raw D sa nn v 0 * exp (2*m),
      mul_nonneg (raw_nn _ _ _ _ _) (exp_pos _).le,fun n => (b n).trans_eq ?_⟩
    unfold q time
    rw [← exp_nat_mul,← exp_nat_mul,mul_assoc,← exp_add]
    congr 2
    push_cast
    ring
  unfold YM.LocalGap.diagonal
  exact ((Complex.re_le_norm _).trans ((norm_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_left u (norm_nonneg _)))).trans_eq (by ring)

#print axioms clock
#print axioms unbounded
#print axioms q_pos
#print axioms read
#print axioms raw_nn
#print axioms base_pos
#print axioms shape
#print axioms cap_iff
#print axioms individual
end LastSignal

