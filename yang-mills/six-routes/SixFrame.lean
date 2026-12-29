import Winding146
/-!
Six real unit vectors in four dimensions cannot all be nearly
orthogonal. We use the frame-potential (Welch) inequality. Select
one pair AFTER integration, so it is a fixed probe of the law.
-/
open MeasureTheory Finset Module
open scoped InnerProductSpace
noncomputable section
namespace SixFrame

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V]

theorem frame (dim : finrank ℝ V = 4) (u : Fin 6 → V) (unit : ∀ i, ‖u i‖ = 1) :
    9 ≤ ∑ i, ∑ j, (inner ℝ (u i) (u j))^2 := by
  let b := stdOrthonormalBasis ℝ V
  let v := fun k => ∑ i, inner ℝ (b k) (u i) • u i
  have tr : ∑ k, inner ℝ (v k) (b k) = 6 := by
    simp only [v,sum_inner,real_inner_smul_left]
    rw [sum_comm]
    have h (i) : ∑ k, inner ℝ (b k) (u i) * inner ℝ (u i) (b k) = 1 := by
      simp_rw [mul_comm (inner ℝ (b _) (u i))]
      rw [b.sum_inner_mul_inner,real_inner_self_eq_norm_sq,unit]
      norm_num
    simp [h]
  have sq : ∑ k, ‖v k‖^2 = ∑ i, ∑ j, (inner ℝ (u i) (u j))^2 := by
    simp only [← real_inner_self_eq_norm_sq,v,sum_inner,inner_sum,
      real_inner_smul_left,real_inner_smul_right]
    rw [sum_comm]
    apply sum_congr rfl
    intro i _
    rw [sum_comm]
    apply sum_congr rfl
    intro j _
    calc
      _ = ∑ k, (inner ℝ (u i) (b k) * inner ℝ (b k) (u j)) *
          inner ℝ (u i) (u j) := by
        apply sum_congr rfl
        intro k _
        rw [real_inner_comm (u i) (b k),real_inner_comm (u i) (u j)]
        ring
      _ = _ := by rw [← sum_mul,b.sum_inner_mul_inner,sq]
  have p (k) : 3*inner ℝ (v k) (b k) - 9/4 ≤ ‖v k‖^2 := by
    have h := sq_nonneg ‖v k - (3/2:ℝ) • b k‖
    rw [norm_sub_sq_real,real_inner_smul_right,norm_smul,b.orthonormal.norm_eq_one,
      Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ)<3/2)] at h
    linarith only [h]
  have lower := sum_le_sum (s:=univ) (fun k _ => p k)
  rw [sum_sub_distrib,← mul_sum,tr,sq,sum_const,card_univ,Fintype.card_fin,dim] at lower
  norm_num at lower
  exact lower

variable {X : Type*} [MeasurableSpace X]

theorem pick (ρ : Measure X) [IsProbabilityMeasure ρ]
    (F : Fin 6 → Fin 6 → X → ℝ)
    (integ : ∀ i j, Integrable (F i j) ρ)
    (total : ∀ x, 9 ≤ ∑ i, ∑ j, F i j x)
    (diag : ∀ i x, F i i x = 1) :
    ∃ i j, i ≠ j ∧ 1/10 ≤ ∫ x, F i j x ∂ρ := by
  have hi (i) : Integrable (fun x => ∑ j, F i j x) ρ :=
    integrable_finsetSum _ (fun j _ => integ i j)
  have h := integral_mono (μ:=ρ) (integrable_const (9:ℝ))
    (integrable_finsetSum univ (fun i _ => hi i)) total
  rw [integral_const,probReal_univ,one_smul,integral_finsetSum _ (fun i _ => hi i)] at h
  simp_rw [fun i => integral_finsetSum univ (fun j _ => integ i j)] at h
  by_contra! bad
  have row (i : Fin 6) : (∑ j, ∫ x, F i j x ∂ρ) < 3/2 := by
    rw [← add_sum_erase _ _ (mem_univ i)]
    simp only [diag,integral_const,probReal_univ,one_smul]
    have ne : (univ.erase i).Nonempty := by
      rw [← card_pos,card_erase_of_mem (mem_univ i),card_univ,Fintype.card_fin]
      decide
    have t := sum_lt_sum_of_nonempty ne (fun j hj => bad i j (mem_erase.mp hj).1.symm)
    rw [sum_const,card_erase_of_mem (mem_univ i),card_univ,Fintype.card_fin] at t
    rw [show ((6-1:ℕ) • (1/10:ℝ)) = 1/2 by norm_num] at t
    linarith only [t]
  have s := sum_lt_sum_of_nonempty (univ_nonempty : (univ : Finset (Fin 6)).Nonempty)
    (fun i _ => row i)
  rw [sum_const,card_univ,Fintype.card_fin] at s
  norm_num at s
  linarith

#print axioms frame
#print axioms pick
end SixFrame

