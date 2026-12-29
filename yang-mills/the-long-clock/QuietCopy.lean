import ReturnClock

/-!
Rescale the earlier two-endpoint function by twice the one-tick
return. Both the tracking error and the spatial gradient can then
be bounded by the very same loss. No static price is assumed.
-/
open MeasureTheory Set Real Refresh OneFunction
open scoped InnerProductSpace
noncomputable section
namespace LongClock

theorem fraction {N r y : ℝ} (hn : 0 < N) (hr : 0 < r) (hy : 0 ≤ y)
    (moment : r^2 ≤ N*y) :
    2*r^2*(1/(y+r)-1/(N+r)) ≤ N-r := by
  have f : 0 < y+r := by positivity
  have g : 0 < N+r := by positivity
  have h : 0 < r*(N+r) := by positivity
  have a : 1/(y+r) ≤ N/(r*(N+r)) := by
    rw [div_le_div_iff₀ f h]
    linarith only [moment]
  apply (mul_le_mul_of_nonneg_left (sub_le_sub a (le_refl (1/(N+r))))
    (by positivity : 0 ≤ 2*r^2)).trans
  have id : 2*r^2*(N/(r*(N+r))-1/(N+r))=2*r*(N-r)/(N+r) := by
    field_simp
  rw [id,div_le_iff₀ g]
  linarith only [sq_nonneg (N-r)]

variable {J K : Type*} [NormedAddCommGroup J] [InnerProductSpace ℝ J] [CompleteSpace J]
    [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]
    {N r y β : ℝ} {p : PairScale.Probe J K} {f : J}

omit [CompleteSpace K] [InnerProductSpace ℝ K] in
theorem tracking (record : Record N r y β p f) (hr : 0 < r) :
    ‖f - (2*r) • avg p.observable‖^2 ≤ N-r := by
  obtain ⟨h,b⟩ := normalized f r hr p.A p.observable record.gi record.endpoint record.jensen
  unfold avg
  rw [norm_sub_sq_real,record.mass,real_inner_smul_right,h,norm_smul,
    Real.norm_eq_abs,mul_pow,sq_abs]
  linarith only [mul_le_mul_of_nonneg_left b hr.le]

theorem derivative (record : Record N r y β p f) (hr : 0 < r) :
    (2*r)^2 * ‖avg p.gradient‖^2 ≤ β*(N-r) := by
  have b := average_cost _ record.di _ record.weight record.gradient
  have hb := record.coupling
  have ht := tracking record hr
  have hn : r ≤ N := sub_nonneg.mp ((sq_nonneg _).trans ht)
  have w := fraction (hr.trans_le hn) hr record.last record.endMoment
  rw [total hb hr record.cont record.nn record.dissipation record.weight,
    record.left,record.right] at b
  have e : β/(y+r)-β/(N+r) = β*(1/(y+r)-1/(N+r)) := by
    simp only [mul_sub,← mul_div_assoc,mul_one]
  rw [e] at b
  unfold avg
  linarith only [mul_le_mul_of_nonneg_left b (sq_nonneg r),
    mul_le_mul_of_nonneg_left w hb.le]

#print axioms fraction
#print axioms tracking
#print axioms derivative
end LongClock

