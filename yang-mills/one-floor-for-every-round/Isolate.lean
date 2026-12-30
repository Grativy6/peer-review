import Threshold2
import LiveGrid
/-! A turn with all peers idle retains an unprojected second moment. -/
open MeasureTheory AllAtOnce RareResponse Pool BothTurns
open scoped ComplexOrder
noncomputable section
namespace SiteFloor
set_option maxHeartbeats 1400000

variable {X : Type*} [Group X] [TopologicalSpace X] [IsTopologicalGroup X]
    [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] (Ω : C(X,ℂ)) (h : X) (s : Set X)

theorem idle_average (hs : ∀ k ∈ s, k=1) {g : X → ℝ} (cg : Continuous g) (x : X) :
    Pool.avg s g x = g x := by
  have fixed : Fixed s g := by intro k hk y; rw [hs k hk,one_mul]
  have e (k : groupOf s) : g (k.val⁻¹*x) = g x := extend cg fixed k⁻¹ x
  unfold Pool.avg
  simp_rw [e]
  simp

variable {m M : ℝ} (mp : 0 < m) (lo : ∀ x, m ≤ weight Ω x) (hi : ∀ x, weight Ω x ≤ M)
include mp lo hi in
theorem piece (hs : ∀ k ∈ s, k=1) {f : X → ℝ} (cf : Continuous f) :
    m^2 * (∫ x, (f x - f (h*x))^2 ∂μ) ≤
      M * AllAtOnce.price * rowValue μ Ω (Real.exp 1) h s f := by
  let C := Real.exp 1
  have cp : 0 < C := Real.exp_pos _
  have cw := wc Ω
  have cq : Continuous (costWeight (weight Ω) h C) := by unfold costWeight; fun_prop
  have pq (x) : 0 < costWeight (weight Ω) h C x :=
    mul_pos (by positivity) (add_pos (mp.trans_le (lo _)) (mul_pos cp (mp.trans_le (lo _))))
  have cd : Continuous (Pool.diff Ω h f) := by unfold Pool.diff; fun_prop
  let v := fun x => Pool.diff Ω h f x ^ 2 / costWeight (weight Ω) h C x
  have cv : Continuous v := (cd.pow 2).div cq fun x => (pq x).ne'
  have id : rowValue μ Ω C h s f = ∫ x, v x ∂μ := by
    unfold rowValue v
    simp_rw [idle_average s hs cd, idle_average s hs cq]
  change _ ≤ _ * rowValue μ Ω C h s f
  rw [id,← integral_const_mul,← integral_const_mul]
  apply integral_mono (int μ (by fun_prop)) (int μ (by fun_prop))
  intro x
  have top : costWeight (weight Ω) h C x ≤ M*AllAtOnce.price := by
    unfold costWeight
    apply (mul_le_mul_of_nonneg_left (add_le_add (hi x) (mul_le_mul_of_nonneg_left (hi (h⁻¹*x)) cp.le))
      (show 0 ≤ 1+C by positivity)).trans
    exact le_of_eq (by unfold AllAtOnce.price C; ring)
  change m^2 * _ ≤ M * AllAtOnce.price * v x
  apply le_trans _ (mul_le_mul_of_nonneg_right top (show 0 ≤ v x from div_nonneg (sq_nonneg _) (pq x).le))
  unfold v Pool.diff
  rw [mul_div_cancel₀ _ (pq x).ne',mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ mp.le (lo x) 2) (sq_nonneg _)

include mp lo hi in
theorem isolate (hs : ∀ k ∈ s, k=1) (F : C(X,ℂ)) :
    m^2 * (∫ x, ‖F x-F (h*x)‖^2 ∂μ) ≤ M * AllAtOnce.price * value μ Ω (Real.exp 1) h s F := by
  have eq (x : X) : ‖F x-F (h*x)‖^2 = ((F x).re - (F (h*x)).re)^2 +
      ((F x).im - (F (h*x)).im)^2 := by
    rw [← Complex.normSq_eq_norm_sq,Complex.normSq_apply,Complex.sub_re,Complex.sub_im];ring
  simp_rw [eq]
  unfold value
  rw [integral_add (int μ (by fun_prop)) (int μ (by fun_prop)),mul_add,mul_add]
  exact add_le_add (piece μ Ω h s mp lo hi hs (by fun_prop)) (piece μ Ω h s mp lo hi hs (by fun_prop))

#print axioms idle_average
#print axioms piece
#print axioms isolate
end SiteFloor
