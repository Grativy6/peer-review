import TurnBack
/-!
Only the symmetrized pair probes are charged. Norms and pairings are
squared-integrable quantities with respect to the same stationary law.
The Gaussian disintegration and derivative identity are analytic inputs.
-/
open Set Real
open scoped InnerProductSpace
noncomputable section
namespace BothWays

/-- The part dropped in the bound is exactly a squared difference. -/
theorem triangle {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (u v : H) (t : ℝ) :
    ‖(1-t) • u + t • v‖^2 + ‖t • u + (1-t) • v‖^2 +
      2*t*(1-t)*‖u-v‖^2 = ‖u‖^2+‖v‖^2 := by
  rw [norm_add_sq_real,norm_add_sq_real,norm_sub_sq_real]
  simp only [real_inner_smul_left,real_inner_smul_right,norm_smul,Real.norm_eq_abs,
    mul_pow,sq_abs]
  ring

theorem average {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (u v : H) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    ‖(1-t) • u + t • v‖^2 + ‖t • u + (1-t) • v‖^2 ≤ ‖u‖^2+‖v‖^2 := by
  have a := ht.1
  have b := sub_nonneg.mpr ht.2
  exact (le_add_of_nonneg_right (show 0 ≤ 2*t*(1-t)*‖u-v‖^2 by positivity)).trans_eq
    (triangle u v t)

theorem cross {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (x y g : H) {N r A : ℝ} (hx : ‖x‖^2=N) (hy : ‖y‖^2=N)
    (hxy : inner ℝ x y = r) (pair : inner ℝ (x+y) g = A+r) :
    (A+r)^2 ≤ 2*(N+r)*‖g‖^2 := by
  have h := pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm (𝕜:=ℝ) (x+y) g) 2
  rw [Real.norm_eq_abs,sq_abs,pair,mul_pow,norm_add_sq_real,hx,hy,hxy] at h
  exact h.trans_eq (by ring)

structure Scores (N r y β C : ℝ) (A V D E : ℝ → ℝ) : Prop where
  mass : 0 ≤ N
  endMoment : r^2 ≤ N*y
  coupling : 0 < β
  static : 0 ≤ C
  cont : ContinuousOn A (Icc 0 1)
  nn : ∀ t ∈ Icc (0:ℝ) 1, 0 ≤ A t
  left : A 0 = N
  right : A 1 = y
  dissipation : ∀ t ∈ Ioo (0:ℝ) 1, HasDerivAt A (-(E t/β)) t
  mixed : ∀ t ∈ Ioo (0:ℝ) 1, (A t+r)^2 ≤ 2*(N+r)*V t
  poincare : ∀ t ∈ Ioo (0:ℝ) 1, V t ≤ C*D t
  gradient : ∀ t ∈ Ioo (0:ℝ) 1, 2*D t ≤ E t

variable {N r y β C : ℝ} {A V D E : ℝ → ℝ}

theorem bill (s : Scores N r y β C A V D E) (hr : 0 < r)
    (t : ℝ) (ht : t ∈ Ioo (0:ℝ) 1) :
    (A t+r)^2 ≤ β*C*(N+r)*(E t/β) := by
  have h := s.mass
  have hβ := s.coupling
  have q := (s.poincare t ht).trans
    (mul_le_mul_of_nonneg_left (show D t ≤ E t/2 by linarith only [s.gradient t ht]) s.static)
  apply (s.mixed t ht).trans
  apply (mul_le_mul_of_nonneg_left q (by positivity : 0 ≤ 2*(N+r))).trans
  right
  field_simp

theorem endpoint (s : Scores N r y β C A V D E) (hr : 0 < r) :
    (1+β*C)*(y+r) ≤ β*C*(N+r) := by
  have q (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) := add_pos_of_nonneg_of_pos (s.nn t ht) hr
  let W := β*C*(N+r)
  let g := fun t => W/(A t+r)-t
  have c : ContinuousOn g (Icc 0 1) :=
    (continuousOn_const.div (s.cont.add continuousOn_const) (fun t ht => (q t ht).ne')).sub
      continuousOn_id
  have derivative (t : ℝ) (ht : t ∈ Ioo (0:ℝ) 1) :
      HasDerivAt g (W*(E t/β)/(A t+r)^2-1) t := by
    have h := ((hasDerivAt_const t W).div ((s.dissipation t ht).add_const r)
      (q t (Ioo_subset_Icc_self ht)).ne').sub (hasDerivAt_id' t)
    convert h using 1
    ring
  have mono : MonotoneOn g (Icc 0 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _) c
    · rw [interior_Icc]
      exact fun t ht => (derivative t ht).differentiableAt.differentiableWithinAt
    intro t ht
    rw [interior_Icc] at ht
    rw [(derivative t ht).deriv]
    apply sub_nonneg.mpr
    apply (le_div_iff₀ (pow_pos (q t (Ioo_subset_Icc_self ht)) 2)).mpr
    rw [one_mul]
    exact bill s hr t ht
  have b := mono (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one) zero_le_one
  have n := add_pos_of_nonneg_of_pos s.mass hr
  have e := q 1 (right_mem_Icc.mpr zero_le_one)
  rw [s.right] at e
  unfold g W at b
  rw [s.left,s.right,sub_zero,mul_div_cancel_right₀ _ n.ne',le_sub_iff_add_le,
    le_div_iff₀ e] at b
  rwa [add_comm 1]

theorem sharp (s : Scores N r y β C A V D E) :
    r ≤ (β*C/(1+β*C))*N := by
  have b := mul_nonneg s.coupling.le s.static
  have h := s.mass
  by_cases hr : 0 < r
  · rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
    apply le_of_mul_le_mul_left _ (show 0 < N+r by positivity)
    have u := mul_le_mul_of_nonneg_left (endpoint s hr) h
    have w := mul_le_mul_of_nonneg_left s.endMoment (show 0 ≤ 1+β*C by positivity)
    linarith only [u,w]
  · exact (le_of_not_gt hr).trans (by positivity)

#print axioms triangle
#print axioms average
#print axioms cross
#print axioms bill
#print axioms endpoint
#print axioms sharp
end BothWays

