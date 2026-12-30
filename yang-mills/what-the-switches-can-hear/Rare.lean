import Slice
/-! Uniform over all bounded masks, even without any permission rule.
The construction establishing the small-increment hypotheses is a hand proof. -/
open MeasureTheory ProbabilityTheory Filter YM.Blocking YM.OperatorForm YM.PhysicalTime
  YM.Wilson YM.Wilson.TorusProbe YM.Marginal YM.Flux YM.Variational135
  Refresh TurnBack AllAtOnce OrchardDirection
open scoped ProbabilityTheory InnerProductSpace ComplexOrder Topology Classical
noncomputable section
namespace Pool
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 500000
open SecondVoice StandingRoom BothTurns LastSignal LongClock YM.Mosco
attribute [local instance] LongClock.full
variable {u : ℕ → ℝ} {A : ℝ} (B : Family u A)

variable {i : ℕ × ℕ}

def changeMass (i : ℕ × ℕ) (j : Edge i) (g : SU 2) (F : C(Config i,ℂ)) :=
  ∫ x, weight (wave B i) x * ‖F x - F (AllAtOnce.turn j g*x)‖ ∂BothTurns.law i

theorem charge_upper (j : Edge i) (g : SU 2) (F : C(Config i,ℂ))
    {f : Config i → ℝ} (cf : Continuous f) (hf : ∀ x, |f x| ≤ 1) :
    signal (BothTurns.law i) (wave B i) f (AllAtOnce.turn j g) F ≤
      changeMass B i j g F ^ 2 := by
  let h := AllAtOnce.turn j g
  let w := weight (wave B i)
  let a := fun x => ((w x * f x : ℝ):ℂ) * (F x - F (h*x))
  have cw : Continuous w := wc _
  have ca : Continuous a := by unfold a; fun_prop
  have integ : Integrable a (BothTurns.law i) :=
    ca.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace a)
  have b : ‖∫ x, a x ∂BothTurns.law i‖ ≤ changeMass B i j g F := by
    apply (norm_integral_le_integral_norm _).trans
    have c : Continuous (fun x => w x * ‖F x - F (h*x)‖) := by fun_prop
    apply integral_mono integ.norm (int _ c)
    intro x
    have pw : 0 < w x := wpos _ x ((B.d (cell i)).pos x)
    change ‖((w x * f x : ℝ):ℂ) * _‖ ≤ w x * _
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_mul,abs_of_pos pw]
    exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right pw.le (hf x)) (norm_nonneg _)
  apply le_trans _ (pow_le_pow_left₀ (norm_nonneg _) b 2)
  have h₁ := integral_re integ
  have h₂ := integral_im integ
  simp only [RCLike.re_to_complex] at h₁
  simp only [RCLike.im_to_complex] at h₂
  rw [← Complex.normSq_eq_norm_sq,Complex.normSq_apply,← h₁,← h₂]
  simp only [a,Complex.re_ofReal_mul, Complex.im_ofReal_mul,Complex.sub_re,Complex.sub_im]
  unfold signal swing
  simp only [sq]
  exact le_rfl

/-- Squared expenditure on the two disjoint batches. The factors x and y
are the magnitudes of the two coefficients. -/
theorem two_batches {E : Type*} [Fintype E] (charge : E → ℝ)
    (a b : Finset E) (dis : Disjoint a b) {m : ℕ} (ha : a.card = 4*m) (hb : b.card = 4*m)
    (pos : 0 < m) (x y norm2 : ℝ)
    (gram : (x^2+y^2) ≤ 8*norm2)
    (ca : ∀ j ∈ a, charge j ≤ (2*x/m)^2)
    (cb : ∀ j ∈ b, charge j ≤ (2*y/m)^2)
    (off : ∀ j ∉ a ∪ b, charge j = 0) :
    (∑ j, charge j) ≤ 128 / (m:ℝ) * norm2 := by
  classical
  have reduce : (∑ j, charge j) = ∑ j ∈ a ∪ b, charge j :=
    (Finset.sum_subset (Finset.subset_univ _) fun j _ hj => off j hj).symm
  rw [reduce, Finset.sum_union dis]
  apply (add_le_add (Finset.sum_le_sum ca) (Finset.sum_le_sum cb)).trans
  rw [Finset.sum_const,Finset.sum_const,ha,hb,nsmul_eq_mul,nsmul_eq_mul]
  push_cast
  have pm : 0 < (m:ℝ) := by exact_mod_cast pos
  field_simp
  linarith only [gram]

theorem scale_bound (L m a r : ℝ) (hL : 0 < L) (ha : 0 < a)
    (hm : 8*m=L^3) (hr : r ≤ 128/m) : r / a ≤ 1024 / (a*L^3) := by
  have mp : 0 < m := by nlinarith [pow_pos hL 3]
  apply (div_le_div_of_nonneg_right hr ha.le).trans
  rw [← hm]
  exact le_of_eq (by field_simp; ring)

#print axioms charge_upper
#print axioms two_batches
#print axioms scale_bound
end Pool
