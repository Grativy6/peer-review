import Cut
import AnyRound
/-! Compare two independent paths, averaged over the two possible
orientations of the second path and the two orders of the labels. -/
open MeasureTheory
noncomputable section
namespace Difference
set_option maxHeartbeats 560000
def both (a b c d : ℂ) := bill a.re b.re c.re d.re + bill a.im b.im c.im d.im

theorem complex_cut (a b c d : ℂ) :
    (‖a-b‖^2 + ‖c-d‖^2)/4 ≤ both a b c d ∧
    both a b c d ≤ (‖a-b‖^2 + ‖c-d‖^2)/2 := by
  have r := bracket a.re b.re c.re d.re
  have j := bracket a.im b.im c.im d.im
  simp only [both, Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im]
  constructor <;> linarith

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
def meanBill (f g : Lp ℂ 2 μ) :=
  ∫ p : X × X, both (f p.1) (g p.1) (f p.2) (g p.2) ∂(μ.prod μ)

theorem integral_cut (f g : Lp ℂ 2 μ) :
    ‖f-g‖^2 / 2 ≤ meanBill f g ∧ meanBill f g ≤ ‖f-g‖^2 := by
  let d (x : X) := ‖f x - g x‖^2
  have eq : (fun x => ‖(f-g) x‖^2) =ᵐ[μ] d := by
    filter_upwards [Lp.coeFn_sub f g] with x e
    simp only [d,e,Pi.sub_apply]
  have hd : Integrable d μ := by
    apply Integrable.congr _ eq
    exact MemLp.integrable_norm_pow (p:=2) (by simpa using Lp.memLp (f-g)) (by decide)
  have value : (∫ x, d x ∂μ) = ‖f-g‖^2 := by
    rw [← integral_congr_ae eq, ← real_inner_self_eq_norm_sq (f-g), L2.inner_def]
    simp only [real_inner_self_eq_norm_sq]
  let cap (p : X × X) := d p.1 + d p.2
  have ci : Integrable cap (μ.prod μ) := (hd.comp_fst μ).add (hd.comp_snd μ)
  have cv : (∫ p, cap p ∂(μ.prod μ)) = 2*‖f-g‖^2 := by
    unfold cap
    rw [integral_add (hd.comp_fst μ) (hd.comp_snd μ), integral_fun_fst, integral_fun_snd, value]
    simp [Measure.real, two_mul]
  let W (p : X × X) := both (f p.1) (g p.1) (f p.2) (g p.2)
  have hs (p : X × X) : cap p / 4 ≤ W p ∧ W p ≤ cap p / 2 :=
    complex_cut _ _ _ _
  have meas : AEStronglyMeasurable W (μ.prod μ) := by
    have c : Continuous (fun t : (ℂ × ℂ) × (ℂ × ℂ) => both t.1.1 t.1.2 t.2.1 t.2.2) := by
      unfold both bill change
      fun_prop
    let l (x : X) : ℂ × ℂ := (f x,g x)
    have m : AEStronglyMeasurable l μ :=
      (Lp.memLp f).aestronglyMeasurable.prodMk (Lp.memLp g).aestronglyMeasurable
    have a : AEStronglyMeasurable (l ∘ Prod.fst) (μ.prod μ) :=
      m.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst
    have b : AEStronglyMeasurable (l ∘ Prod.snd) (μ.prod μ) :=
      m.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd
    have h : AEStronglyMeasurable (fun p : X × X => (l p.1,l p.2)) (μ.prod μ) :=
      a.prodMk b
    have z := c.comp_aestronglyMeasurable h
    exact z
  have wi : Integrable W (μ.prod μ) := by
    apply (ci.div_const 2).mono' meas
    filter_upwards with p
    have nn : 0 ≤ cap p := add_nonneg (sq_nonneg _) (sq_nonneg _)
    rw [Real.norm_of_nonneg ((div_nonneg nn (by norm_num : (0:ℝ) ≤ 4)).trans (hs p).1)]
    exact (hs p).2
  have lo := integral_mono (ci.div_const 4) wi (fun p => (hs p).1)
  have hi := integral_mono wi (ci.div_const 2) (fun p => (hs p).2)
  rw [integral_div,cv] at lo hi
  change ‖f-g‖^2 / 2 ≤ (∫ p, W p ∂(μ.prod μ)) ∧ (∫ p, W p ∂(μ.prod μ)) ≤ ‖f-g‖^2
  constructor <;> linarith

#print axioms complex_cut
#print axioms integral_cut
end Difference
