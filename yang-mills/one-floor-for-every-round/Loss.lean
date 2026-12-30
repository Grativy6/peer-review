import Isolate
/-! The loss from grouping turns is exactly a weighted square.
The signed density must be projected before the magnitude is taken. -/
open MeasureTheory RareResponse Pool BothTurns
open scoped ComplexOrder
noncomputable section
namespace SiteFloor
set_option maxHeartbeats 1400000
variable {X : Type*} [Group X] [TopologicalSpace X] [IsTopologicalGroup X]
    [CompactSpace X] [T2Space X] [SecondCountableTopology X]
    [MeasurableSpace X] [BorelSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]
    (s : Set X) {q g : X → ℝ}

def penalty (q g : X → ℝ) := ∫ x,
  q x * (g x / q x - avg s g x / avg s q x)^2 ∂μ

theorem exact_loss (cq : Continuous q) (pos : ∀ x, 0 < q x) (cg : Continuous g) :
    (∫ x, g x ^ 2 / q x ∂μ) = (∫ x, (avg s g x)^2 / avg s q x ∂μ) + penalty μ s q g := by
  let f := fun x => avg s g x / avg s q x
  have cf : Continuous f := (smooth s cg).div (smooth s cq) (fun x => (avg_pos s cq pos x).ne')
  have ok : Fixed s f := by
    intro k hk x
    unfold f
    rw [stable s g k hk x,stable s q k hk x]
  have ok₂ : Fixed s (fun x => (f x)^2) := fun k hk x => congrArg (fun y : ℝ => y^2) (ok k hk x)
  have linear : (∫ x, f x * g x ∂μ) = ∫ x, (avg s g x)^2 / avg s q x ∂μ := by
    rw [← project μ cg cf ok]
    apply integral_congr_ae
    filter_upwards with x
    unfold f
    rw [div_mul_eq_mul_div,sq]
  have quad : (∫ x, q x*(f x)^2 ∂μ) = ∫ x, (avg s g x)^2 / avg s q x ∂μ := by
    simp_rw [mul_comm (q _) (_ ^ 2)]
    rw [← project μ cq (f:=fun x => (f x)^2) (cf.pow 2) ok₂]
    apply integral_congr_ae
    filter_upwards with x
    have h := avg_pos s cq pos x
    unfold f
    field_simp
  have a : Integrable (fun x => g x ^ 2 / q x) μ :=
    int μ ((cg.pow 2).div cq (fun x => (pos x).ne'))
  have b : Integrable (fun x => 2*(f x * g x)) μ := int μ (by fun_prop)
  have c : Integrable (fun x => q x*(f x)^2) μ := int μ (by fun_prop)
  have ab : Integrable (fun x => g x^2/q x - 2*(f x*g x)) μ := a.sub b
  have h (x) : q x * (g x/q x - avg s g x / avg s q x)^2 =
      g x^2/q x - 2*(f x*g x) + q x*(f x)^2 := by
    change q x * (g x/q x - f x)^2 = _
    have px := pos x
    field_simp
    ring
  unfold penalty
  simp_rw [h]
  rw [integral_add ab c,integral_sub a b,integral_const_mul,linear,quad]
  ring

def hidden (Ω : C(X,ℂ)) (C : ℝ) (h : X) (l : X → ℝ) :=
  penalty μ s (costWeight (weight Ω) h C) (Pool.diff Ω h l)

theorem account (Ω : C(X,ℂ)) (op : ∀ x, 0 < Ω x) {C : ℝ} (cp : 0 < C)
    (h : X) {l : X → ℝ} (cl : Continuous l) :
    rowValue μ Ω C h ∅ l = rowValue μ Ω C h s l + hidden μ s Ω C h l := by
  have cw := wc Ω
  have cq : Continuous (costWeight (weight Ω) h C) := by unfold costWeight; fun_prop
  have pq (x) : 0 < costWeight (weight Ω) h C x :=
    mul_pos (by positivity) (add_pos (wpos Ω x (op x)) (mul_pos cp (wpos Ω _ (op _))))
  have cd : Continuous (Pool.diff Ω h l) := by unfold Pool.diff; fun_prop
  unfold rowValue
  simp_rw [idle_average ∅ (by simp) cd, idle_average ∅ (by simp) cq]
  exact exact_loss μ s cq pq cd

#print axioms exact_loss
#print axioms account
end SiteFloor
