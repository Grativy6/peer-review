import NoResidue
/-! Divide out a valid decay exponent on the centered subspace.
The rescaled maps need not be contractions on the vacuum. -/
open Filter Real YM.PhysicalTime YM.OperatorForm YM.Mosco LastSignal
open scoped InnerProductSpace Topology
noncomputable section
namespace SecondVoice
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (D : H →ₗ.[ℂ] H) (sa : IsSelfAdjoint D)
  (nn : ∀ v : D.domain, 0 ≤ (inner ℂ v.val (D v)).re)
local notation "S" => heatFlow D sa nn

def scaled (m t : ℝ) := (exp (m*t):ℂ) • (S t)
variable {m : ℝ} (decay : CenteredDecay D sa (heatFlow D sa nn) m)
local notation "P" => scaled D sa nn m

theorem adds {t s : ℝ} (ht : 0 ≤ t) (hs : 0 ≤ s) (x : H) :
    P (t+s) x = P t (P s x) := by
  unfold scaled
  rw [smul_apply,smul_apply,
    smul_apply,map_smul,smul_smul,mul_add,Real.exp_add,
    Complex.ofReal_mul,(heat_laws D sa nn).1.add_apply _ ht _ hs]

theorem stays {t : ℝ} (ht : 0 ≤ t) {x : H} (hx : x ∈ D.kerᗮ) :
    P t x ∈ D.kerᗮ :=
  Submodule.smul_mem _ _ (orbit_mem_complement (heat_laws D sa nn).1 _ sa
    (heat_laws D sa nn).2 hx t ht)

theorem symm {t : ℝ} (ht : 0 ≤ t) (x y : H) :
    inner ℂ (P t x) y = inner ℂ x (P t y) := by
  rw [scaled,smul_apply,smul_apply,
    inner_smul_left,inner_smul_right,Complex.conj_ofReal,(ShortTime.heat_law D sa nn).sym _ ht]

include decay
theorem shrinks {t : ℝ} (ht : 0 ≤ t) {x : H} (hx : x ∈ D.kerᗮ) :
    ‖P t x‖ ≤ ‖x‖ := by
  rw [scaled,smul_apply,norm_smul,Complex.norm_real,
    Real.norm_eq_abs,abs_of_pos (exp_pos _)]
  apply (mul_le_mul_of_nonneg_left ((centeredDecay_iff _ _ _).mp decay t ht x hx)
    (exp_pos (m*t)).le).trans_eq
  rw [← mul_assoc,← exp_add,neg_mul,add_neg_cancel,exp_zero,one_mul]

theorem fall {t : ℝ} (ht : 0 ≤ t) {x : H} (hx : x ∈ D.kerᗮ) :
    ‖x-P t x‖^2 + ‖P t x‖^2 ≤ ‖x‖^2 := by
  have hp := show 0 ≤ t/2 by positivity
  have u := shrinks D sa nn decay hp (stays D sa nn (m:=m) hp hx)
  rw [← adds D sa nn hp hp,add_halves] at u
  have e : (inner ℂ x (P t x)).re = ‖P (t/2) x‖^2 := by
    conv_lhs => rw [← add_halves t]
    rw [adds D sa nn hp hp,← SecondVoice.symm D sa nn hp,norm_sq_eq_re_inner (𝕜:=ℂ)]
    rfl
  rw [norm_sub_sq (𝕜:=ℂ)]
  change ‖x‖^2-2*(inner ℂ x (P t x)).re+‖P t x‖^2+‖P t x‖^2 ≤ _
  linarith only [e,pow_le_pow_left₀ (norm_nonneg _) u 2]

theorem drop {x : H} (hx : x ∈ D.kerᗮ) {t s : ℝ} (hs : 0 ≤ s) (h : s ≤ t) :
    ‖P s x - P t x‖^2 ≤ ‖P s x‖^2-‖P t x‖^2 := by
  have u := fall D sa nn decay (sub_nonneg.mpr h) (stays D sa nn (m:=m) hs hx)
  rw [← adds D sa nn (sub_nonneg.mpr h) hs,sub_add_cancel] at u
  exact le_sub_iff_add_le.mpr u

#print axioms adds
#print axioms stays
#print axioms symm
#print axioms shrinks
#print axioms fall
#print axioms drop
end SecondVoice
