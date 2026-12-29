import QuietCopy
/-!
Stationary time blocks use the same two-endpoint signal on disjoint
pairs. Velocities are orthogonal at each auxiliary time. Their
integrals need not be orthogonal, and the endpoint signals may be
highly correlated.
-/
open Finset MeasureTheory Refresh OneFunction
open scoped InnerProductSpace
noncomputable section
namespace LongClock
variable {L : Type*} [NormedAddCommGroup L] [InnerProductSpace ℝ L]

theorem twice_cost (x y : L) : ‖x+y‖^2 ≤ 2*‖x‖^2+2*‖y‖^2 := by
  have p := sq_nonneg ‖x-y‖
  rw [norm_sub_sq_real] at p
  rw [norm_add_sq_real]
  linarith

theorem transfer_error (x y p q : L) :
    ‖(x-y)-(p-q)‖^2 ≤ 2*‖x-p‖^2+2*‖y-q‖^2 := by
  rw [show (x-y)-(p-q) = (x-p)+(-(y-q)) by abel]
  simpa only [norm_neg] using twice_cost (x-p) (-(y-q))

omit [InnerProductSpace ℝ L] in
theorem sum_sq (f : ℕ → L) (n : ℕ) :
    ‖∑ j ∈ range n, f j‖^2 ≤ n * ∑ j ∈ range n, ‖f j‖^2 := by
  have b := Finset.sum_mul_sq_le_sq_mul_sq (range n) (fun _ => (1:ℝ)) (fun j => ‖f j‖)
  apply (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans
  simpa using b

theorem perp (f : ℕ → L) (n : ℕ)
    (cross : ∀ i < n, ∀ j < n, i ≠ j → inner ℝ (f i) (f j) = 0) :
    ‖∑ j ∈ range n, f j‖^2 = ∑ j ∈ range n, ‖f j‖^2 := by
  rw [← real_inner_self_eq_norm_sq,sum_inner]
  refine sum_congr rfl ?_
  intro i hi
  rw [inner_sum,sum_eq_single i,real_inner_self_eq_norm_sq]
  · intro j hj h
    exact cross i (mem_range.mp hi) j (mem_range.mp hj) (Ne.symm h)
  · exact fun h => (h hi).elim

omit [InnerProductSpace ℝ L] in
theorem errors (v : L) (d : ℕ → L) (n : ℕ) {δ : ℝ}
    (bd : ∀ j < n, ‖v-d j‖^2 ≤ (32*(j:ℝ)+8)*δ) (nn : 0 ≤ δ) :
    (∑ j ∈ range n, ‖v-d j‖^2) ≤ 16*(n:ℝ)^2*δ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,Nat.cast_succ]
    linarith only [ih (fun j h => bd j (Nat.lt_succ_of_lt h)),bd n n.lt_succ_self,nn]

theorem balance (v : L) (d : ℕ → L) {n : ℕ} (hn : 0 < n) {δ B : ℝ}
    (nn : 0 ≤ δ) (err : ∀ j < n, ‖v-d j‖^2 ≤ (32*(j:ℝ)+8)*δ)
    (cost : ‖∑ j ∈ range n, d j‖^2 ≤ n*B*δ) :
    ‖v‖^2 ≤ (32*(n:ℝ)+2*B/n)*δ := by
  have x : 0 < (n:ℝ) := by positivity
  have a := twice_cost (∑ j ∈ range n, (v-d j)) (∑ j ∈ range n, d j)
  have b := (sum_sq (fun j => v-d j) n).trans
    (mul_le_mul_of_nonneg_left (errors v d n err nn) x.le)
  have e : (∑ j ∈ range n, (v-d j)) + (∑ j ∈ range n, d j) = (n:ℝ) • v := by
    rw [sum_sub_distrib,sub_add_cancel,sum_const,card_range,Nat.cast_smul_eq_nsmul]
  rw [e,norm_smul,Real.norm_eq_abs,abs_of_pos x,mul_pow] at a
  apply le_of_mul_le_mul_left _ (pow_pos x 2)
  calc
    _ ≤ 32*(n:ℝ)^3*δ+2*(n:ℝ)*B*δ := by linarith only [a,b,cost]
    _ = _ := by field_simp

variable [CompleteSpace L]

theorem kinetic (v : ℕ → ℝ → L) (n : ℕ) (b : ℝ)
    (int : ∀ i < n, Integrable (v i) clock)
    (speed : ∀ t ∈ Set.Ioo (0:ℝ) 1, ∀ i < n, ‖v i t‖^2 ≤ b)
    (orth : ∀ t ∈ Set.Ioo (0:ℝ) 1, ∀ i < n, ∀ j < n, i ≠ j →
      inner ℝ (v i t) (v j t) = 0) :
    ‖∑ j ∈ range n, avg (v j)‖^2 ≤ n*b := by
  let w := fun t => ∑ j ∈ range n, v j t
  have iw : Integrable w clock := integrable_finsetSum _ (fun j hj => int j (mem_range.mp hj))
  have point (t) (ht : t ∈ Set.Ioo (0:ℝ) 1) : 2*‖w t‖^2 ≤ 2*(n*b) := by
    unfold w
    rw [perp _ _ (orth t ht)]
    apply mul_le_mul_of_nonneg_left _ (by norm_num : (0:ℝ) ≤ 2)
    simpa using (sum_le_card_nsmul (range n) (fun j => ‖v j t‖^2) b
      (fun j hj => speed t ht j (mem_range.mp hj)))
  have z := average_cost w iw _ (integrable_const _) point
  unfold w at z
  rw [integral_const,probReal_univ,one_smul,
    integral_finsetSum _ (fun i hi => int i (mem_range.mp hi))] at z
  exact le_of_mul_le_mul_left z (by norm_num : (0:ℝ)<2)

#print axioms twice_cost
#print axioms transfer_error
#print axioms sum_sq
#print axioms perp
#print axioms errors
#print axioms balance
#print axioms kinetic
end LongClock

