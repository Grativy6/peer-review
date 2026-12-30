import SpatialFloor
/-! A weighted orthogonal projection onto functions fixed by the chosen turns.
The numerator and denominator use the same orbit. -/
open MeasureTheory
noncomputable section
namespace AfterStep
set_option maxHeartbeats 1300000
variable {X : Type*} [Group X] [TopologicalSpace X] [IsTopologicalGroup X]
    [CompactSpace X] [MeasurableSpace X] [BorelSpace X]

def shrink (s : Set X) (w f : X → ℝ) (x : X) :=
  Pool.avg s (fun y => w y * f y) x / Pool.avg s w x

theorem shrink_fixed (s : Set X) (w f : X → ℝ) :
    Pool.Fixed s (shrink s w f) := by
  intro k hk x
  unfold shrink
  rw [Pool.stable s (fun y => w y * f y) k hk x, Pool.stable s w k hk x]

variable [T2Space X] [SecondCountableTopology X]
    (μ : Measure X) [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]
    (s : Set X) {w f : X → ℝ} (cw : Continuous w) (wp : ∀ x, 0 < w x) (cf : Continuous f)

include cw wp cf in
theorem shrink_cont : Continuous (shrink s w f) :=
  (Pool.smooth s (g:=fun y => w y * f y) (cw.mul cf)).div (Pool.smooth s cw)
    (fun x => (Pool.avg_pos s cw wp x).ne')

include cw wp cf in
theorem shrink_pair {v : X → ℝ} (cv : Continuous v) (fixed : Pool.Fixed s v) :
    (∫ x, v x * (w x * f x) ∂μ) =
      ∫ x, v x * (w x * shrink s w f x) ∂μ := by
  have cr := shrink_cont s cw wp cf
  have ok : Pool.Fixed s (fun x => v x * shrink s w f x) := by
    intro k hk x
    exact congrArg₂ (· * ·) (fixed k hk x) (shrink_fixed s w f k hk x)
  have eq (x) : v x * Pool.avg s (fun y => w y * f y) x =
      v x * shrink s w f x * Pool.avg s w x := by
    rw [mul_assoc]
    unfold shrink
    rw [div_mul_cancel₀ _ (Pool.avg_pos s cw wp x).ne']
  rw [← Pool.project μ (g:=fun y => w y * f y) (cw.mul cf) cv fixed]
  simp_rw [eq]
  rw [Pool.project μ (f:=fun x => v x * shrink s w f x) cw (cv.mul cr) ok]
  exact integral_congr_ae (Filter.Eventually.of_forall fun x => by ring)

include cw wp cf in
theorem shrink_square {v : X → ℝ} (cv : Continuous v) (fixed : Pool.Fixed s v) :
    (∫ x, w x * (f x - v x)^2 ∂μ) =
      (∫ x, w x * (f x - shrink s w f x)^2 ∂μ) +
      (∫ x, w x * (shrink s w f x - v x)^2 ∂μ) := by
  let r := shrink s w f
  let u := fun x => r x - v x
  have cr : Continuous r := shrink_cont s cw wp cf
  have cu : Continuous u := cr.sub cv
  have ok : Pool.Fixed s u := by
    intro k hk x
    exact congrArg₂ (· - ·) (shrink_fixed s w f k hk x) (fixed k hk x)
  have h : (∫ x, u x * (w x * f x) ∂μ) = ∫ x, u x * (w x * r x) ∂μ :=
    shrink_pair μ s cw wp cf cu ok
  have i : Integrable (fun x => w x * (f x - r x)^2) μ := BothTurns.int μ (by fun_prop)
  have j : Integrable (fun x => w x * (r x - v x)^2) μ := BothTurns.int μ (by fun_prop)
  have ij : Integrable (fun x => w x * (f x - r x)^2 + w x * (r x - v x)^2) μ := i.add j
  have a : Integrable (fun x => u x * (w x * f x)) μ := BothTurns.int μ (by fun_prop)
  have b : Integrable (fun x => u x * (w x * r x)) μ := BothTurns.int μ (by fun_prop)
  have cross : Integrable (fun x => 2 * (u x * (w x * f x) - u x * (w x * r x))) μ :=
    (a.sub b).const_mul 2
  have decomp (x) : w x * (f x - v x)^2 =
      w x * (f x - r x)^2 + w x * (r x - v x)^2 +
      2 * (u x * (w x * f x) - u x * (w x * r x)) := by
    unfold u
    ring
  simp_rw [decomp]
  rw [integral_add ij cross, integral_add i j, integral_const_mul, integral_sub a b,
    h, sub_self, mul_zero, add_zero]

#print axioms shrink_fixed
#print axioms shrink_cont
#print axioms shrink_pair
#print axioms shrink_square
end AfterStep
