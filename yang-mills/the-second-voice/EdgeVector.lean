import ScaleAway
/-! Only nonnegative time is used. -/
open Filter Real YM.PhysicalTime YM.OperatorForm YM.Mosco LastSignal
open scoped InnerProductSpace Topology
noncomputable section
namespace SecondVoice
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (D : H →ₗ.[ℂ] H) (sa : IsSelfAdjoint D)
  (nn : ∀ v : D.domain, 0 ≤ (inner ℂ v.val (D v)).re)
local notation "S" => heatFlow D sa nn

variable {m : ℝ} (decay : CenteredDecay D sa (heatFlow D sa nn) m)
local notation "P" => scaled D sa nn m

def Line (m : ℝ) (y : H) :=
  y ∈ D.kerᗮ ∧ y ≠ 0 ∧ ∀ t : ℝ, 0 ≤ t → S t y = (exp (-m*t):ℂ) • y

include decay
theorem cauchy {x : H} (hx : x ∈ D.kerᗮ) :
    CauchySeq (fun n : ℕ => P (n:ℝ) x) := by
  let f : ℕ → ℝ := fun n => ‖P (n:ℝ) x‖^2
  have le (n k : ℕ) (h : k ≤ n) : ‖P k x - P n x‖^2 ≤ f k - f n :=
    SecondVoice.drop D sa nn decay hx (Nat.cast_nonneg _) (by exact_mod_cast h)
  have down : Antitone f := fun k n h =>
    sub_nonneg.mp ((sq_nonneg _).trans (le n k h))
  have bd : BddBelow (Set.range f) := by
    refine ⟨0,?_⟩
    rintro _ ⟨i,rfl⟩
    exact sq_nonneg _
  apply Metric.cauchySeq_iff'.mpr
  intro e he
  obtain ⟨k,hk⟩ := ((tendsto_atTop_ciInf down bd).eventually
    (gt_mem_nhds (show (⨅ j, f j) < (⨅ j, f j) + e^2 from
      lt_add_of_pos_right _ (sq_pos_of_pos he)))).exists
  refine ⟨k,fun n h => ?_⟩
  rw [dist_comm,dist_eq_norm]
  apply (sq_lt_sq₀ (norm_nonneg _) he.le).mp
  exact (le n k h).trans_lt (by linarith only [hk,ciInf_le bd n])

theorem fixed {x : H} (hx : x ∈ D.kerᗮ) :
    ∃ y ∈ D.kerᗮ, Tendsto (fun n : ℕ => P (n:ℝ) x) atTop (𝓝 y) ∧
      ∀ t : ℝ, 0 ≤ t → P t y = y := by
  obtain ⟨y,lim⟩ := cauchySeq_tendsto_of_complete (cauchy D sa nn decay hx)
  have orth : y ∈ D.kerᗮ := D.ker.isClosed_orthogonal.mem_of_tendsto lim
    (Eventually.of_forall fun n => stays D sa nn (Nat.cast_nonneg n) hx)
  have sh : P 1 y = y := by
    apply tendsto_nhds_unique (((P 1).continuous.tendsto y).comp lim)
    apply ((tendsto_add_atTop_iff_nat 1).mpr lim).congr
    intro n
    simp only [Function.comp_apply,Nat.cast_add,Nat.cast_one,add_comm (n:ℝ) 1,
      adds D sa nn zero_le_one (Nat.cast_nonneg _)]
  have full (n : ℕ) : P (n:ℝ) y = y := by
    induction n with
    | zero =>
      rw [Nat.cast_zero,scaled,smul_apply,(heat_laws D sa nn).1.zero_apply]
      simp
    | succ n ih =>
      rw [Nat.cast_succ,adds D sa nn (Nat.cast_nonneg _) zero_le_one,sh,ih]
  refine ⟨y,orth,lim,?_⟩
  intro t ht
  obtain ⟨k,hk⟩ := exists_nat_gt t
  have u := shrinks D sa nn decay (sub_nonneg.mpr hk.le) (stays D sa nn (m:=m) ht orth)
  rw [← adds D sa nn (sub_nonneg.mpr hk.le) ht,sub_add_cancel,full] at u
  have v := fall D sa nn decay ht orth
  have z : ‖y-P t y‖^2 = 0 :=
    le_antisymm (by linarith only [v,pow_le_pow_left₀ (norm_nonneg _) u 2]) (sq_nonneg _)
  exact (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp z))).symm

omit decay in
theorem unscale {y : H} (hy : y ∈ D.kerᗮ) (ne : y ≠ 0)
    (f : ∀ t : ℝ, 0 ≤ t → P t y = y) : Line D sa nn m y := by
  refine ⟨hy,ne,fun t ht => ?_⟩
  rw [neg_mul,exp_neg,Complex.ofReal_inv]
  exact (eq_inv_smul_iff₀ (Complex.ofReal_ne_zero.mpr (exp_pos _).ne')).mpr (f t ht)

omit decay in
theorem sampled (x : H) (n : ℕ) :
    raw D sa nn x n / (q m)^n = q m * ‖P ((n+1:ℕ):ℝ) x‖^2 := by
  rw [LastSignal.read,(ShortTime.heat_law _ _ _).unit,scaled,smul_apply,norm_smul,
    Complex.norm_real,Real.norm_eq_abs,abs_of_pos (exp_pos _),mul_pow,q,exp_neg,Nat.cast_succ,
    mul_add,mul_one,exp_add,mul_comm m (n:ℝ),exp_nat_mul]
  field_simp
  rw [div_pow,one_pow,← pow_mul,← pow_mul,Nat.mul_comm 2 n]
  field_simp

#print axioms cauchy
#print axioms fixed
#print axioms unscale
#print axioms sampled
end SecondVoice
