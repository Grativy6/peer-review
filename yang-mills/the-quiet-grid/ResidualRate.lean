import SignalBounds
import Strip
import LowWindow

/-! Combine the root-volume estimate and the existing finite probes.
The lifting of the density calculation to the physical operator is a
separate input. No retained coercivity estimate is postulated as a conclusion.
-/
open YM.Mosco YM.PhysicalTime YM.OperatorForm YM.Wilson ProbeBridge Real MeasureTheory
open scoped InnerProductSpace NNReal
noncomputable section
namespace ResidualRate

theorem mass {η : ℝ} (j : ℕ) (h : 0 ≤ η)
    {x y : ℝ} (hy : 0 ≤ y) (est : x^2 ≤ (j:ℝ)*η^2*y^2) :
    x ≤ √(j:ℝ)*η*y := by
  have t : (√(j:ℝ)*η*y)^2 = (j:ℝ)*η^2*y^2 := by
    rw [mul_pow,mul_pow,sq_sqrt (by positivity)]
  nlinarith only [est,t,show 0 ≤ √(j:ℝ)*η*y by positivity]

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [CompleteSpace V] (S : V →L[ℂ] V) (D : V →ₗ.[ℂ] V)
    (Ω : V) (C L : Submodule ℂ V) [C.HasOrthogonalProjection]

theorem residual {a m β : ℝ} {r n j : ℕ}
    (ha : 0 < a) (hm : 0 < m) (small : a*m ≤ 1/2) (hn : 0 < n) (hj : 0 < j)
    (size : 4+16*(n:ℝ)^2*(6*β+log (4*√(j:ℝ)/(a*m))) ≤ r)
    (phys : VacuumHamiltonian S a Ω D) (ne : (positiveEnergies D).Nonempty)
    (vac : Ω ∈ Cᗮ) (original : ReadsBand S D Ω L a (m/2))
    (lifted : ∀ x ∈ C, ‖S x‖^2 ≤ (j:ℝ)*(Price.deviation β r n)^2*‖x‖^2) :
    ReadsBand S D Ω (Strip.rest C L) a m := by
  apply Strip.surviving_test S C L D Ω ha hm small phys ne vac original
  intro x hx
  have d := mass j (show 0 ≤ Price.deviation β r n from (exp_pos _).le)
    (norm_nonneg _) (lifted x hx)
  exact d.trans (mul_le_mul_of_nonneg_right (SignalBounds.threshold ha hm hn hj size)
    (norm_nonneg _))

omit [CompleteSpace V] [C.HasOrthogonalProjection] in
theorem compression {a m : ℝ} (small : a*m ≤ 1/2)
    (fast : ∀ x ∈ C, ‖S x‖ ≤ a*m/4*‖x‖)
    (x : V) (hx : x ∈ C) :
    (inner ℂ x (S x)).re ≤ 1/8 * ‖x‖^2 := by
  have r := (Complex.re_le_norm (inner ℂ x (S x))).trans
    ((norm_inner_le_norm x (S x)).trans (mul_le_mul_of_nonneg_left (fast x hx) (norm_nonneg x)))
  linarith only [r,mul_le_mul_of_nonneg_right small (sq_nonneg ‖x‖)]

omit [C.HasOrthogonalProjection] in
/-- Every fixed low-energy band meets the fast measurement weakly. -/
theorem invisible (sa : IsSelfAdjoint D)
    (nn : ∀ u : D.domain, 0 ≤ (inner ℂ u.val (D u)).re)
    {a d : ℝ} (ha : 0 < a) (heat : heatFlow D sa nn a = S)
    (fast : ∀ x ∈ C, ‖S x‖ ≤ d*‖x‖) (E : ℝ≥0) (x : V) (hx : x ∈ C) :
    ‖window D sa nn E x‖ ≤ exp (a*(E:ℝ))*d*‖x‖ := by
  have b := window_control D sa nn ha E x
  rw [heat] at b
  exact b.trans ((mul_le_mul_of_nonneg_left (fast x hx) (exp_pos _).le).trans_eq
    (mul_assoc _ _ _).symm)

#print axioms mass
#print axioms residual
#print axioms compression
#print axioms invisible
end ResidualRate

