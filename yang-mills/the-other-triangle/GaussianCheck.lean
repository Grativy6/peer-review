import Scale
/-!
A nonempty family of exact equality inputs for every positive pair
of parameters. These are the scalar data of a one-dimensional Gaussian
channel. The distributional derivation is in the note.
-/
open MeasureTheory Set Real
noncomputable section
namespace GaussianCheck

def channel (b : ℝ) := b/(1+b)
def profile (b t : ℝ) := b*(1+channel b)/(b+t)-channel b
def energy (β b t : ℝ) := β*(b*(1+channel b))/(b+t)^2

theorem derivative {β b t : ℝ} (hβ : 0 < β) (hb : 0 < b) (ht : 0 < t) :
    HasDerivAt (profile b) (-(energy β b t/β)) t := by
  have q := ((hasDerivAt_const t (b*(1+channel b))).div
    ((hasDerivAt_id' t).const_add b) (ne_of_gt (show 0 < b+t by positivity))).sub_const
      (channel b)
  convert q using 1
  · rfl
  unfold energy
  field_simp
  ring

theorem ends {b : ℝ} (hb : 0 < b) :
    profile b 0 = 1 ∧ profile b 1 = (channel b)^2 := by
  unfold profile channel
  constructor <;> field_simp <;> ring

theorem positive {b t : ℝ} (hb : 0 < b) (h : t ∈ Icc (0:ℝ) 1) :
    0 ≤ profile b t := by
  have ht := h.1
  unfold profile channel
  rw [sub_nonneg,div_le_div_iff₀ (by positivity) (by positivity)]
  field_simp
  nlinarith [h.2]

theorem weight {β C : ℝ} (hp : 0 < β) (hc : 0 < C) {t : ℝ} (ht : 0 < t) :
    OneFunction.density (profile (β*C)) (energy β (β*C)) (channel (β*C)) t =
      1/(C*(1+channel (β*C))) := by
  unfold OneFunction.density profile energy
  have h : 0 < channel (β*C) := by unfold channel; positivity
  rw [sub_add_cancel]
  field_simp

set_option maxHeartbeats 1400000 in
theorem attained {β C : ℝ} (hp : 0 < β) (hc : 0 < C) :
    let r := channel (β*C)
    ∃ w g d : ℝ, OneFunction.Data 1 r (r^2) β C (profile (β*C)) (energy β (β*C))
      w (fun _ => g) (fun _ => d) ∧ r = β*C/(1+β*C)*1 := by
  intro r
  have hr : 0 < r := by unfold r channel;positivity
  let w := √(2*(1+r))
  let g := w⁻¹
  let d := g/√C
  have hw : 0 < w := by unfold w; positivity
  have w2 : w^2 = 2*(1+r) := Real.sq_sqrt (by positivity)
  have dg : g^2 = C*d^2 := by
    unfold d
    rw [div_pow,Real.sq_sqrt hc.le,mul_div_cancel₀ _ hc.ne']
  refine ⟨w,g,d,?_,by rw [mul_one];rfl⟩
  have edge := ends (mul_pos hp hc)
  refine ⟨zero_le_one,sq_nonneg _,by simp,hp,hc.le,?_,fun _ h => positive (mul_pos hp hc) h,
    edge.1,edge.2,fun _ h => derivative hp (mul_pos hp hc) h.1,?_,integrable_const _,
    integrable_const _,?_,?_,?_,?_⟩
  · unfold profile
    apply ContinuousOn.sub _ continuousOn_const
    exact continuousOn_const.div (continuousOn_const.add continuousOn_id)
      (fun t ht => (add_pos_of_pos_of_nonneg (mul_pos hp hc) ht.1).ne')
  · apply (integrable_const (μ:=OneFunction.clock) (1/(C*(1+r)))).congr
    filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioo (a:=(0:ℝ)) (b:=1))]
      with t ht
    exact (weight hp hc ht.1).symm
  · rw [Real.norm_eq_abs,sq_abs,w2]
  · intro t _
    simp [g,hw.ne']
  · intro t ht
    rw [Real.norm_eq_abs,sq_abs,weight hp hc ht.1]
    change 2*d^2 ≤ 1/(C*(1+r))
    have gg : g^2 = 1/(2*(1+r)) := by
      unfold g
      rw [inv_pow,w2,one_div]
    rw [le_div_iff₀ (by positivity)]
    have u := (eq_div_iff (by positivity : 2*(1+r) ≠ 0)).mp gg
    rw [dg] at u
    linarith only [u]
  · simp only [integral_const,probReal_univ,one_smul,Real.norm_eq_abs,sq_abs]
    exact dg.le

theorem strong {β : ℝ} (hp : 0 < β) (hc : β ≤ 1/12) :
    let C := 1/(2-20*β)
    0 < C ∧ channel (β*C) = β/(2-19*β) ∧ channel (β*C) ≤ 1/5 := by
  intro C
  have h : 0 < 2-20*β := by linarith
  have k : 0 < 2-19*β := by linarith
  have u : 0 < C := one_div_pos.mpr h
  have eq : channel (β*C) = β/(2-19*β) := by
    unfold channel
    rw [div_eq_div_iff (by positivity) k.ne']
    have ck : C*(2-20*β)=1 := by unfold C; exact one_div_mul_cancel h.ne'
    linarith only [congrArg (fun x : ℝ => β*x) ck]
  exact ⟨u,eq,eq.trans_le ((div_le_iff₀ k).mpr (by linarith))⟩

#print axioms derivative
#print axioms ends
#print axioms positive
#print axioms weight
#print axioms attained
#print axioms strong
end GaussianCheck

