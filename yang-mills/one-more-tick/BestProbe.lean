import BandLimit

/-!
Choose a single maximizer after discarding the vacuum. It can miss other
individual directions. The guarantee is on its Rayleigh value compared
with every centered unit vector, including those outside its finite span.
-/
open Real YM.Wilson Set Metric
open scoped InnerProductSpace
noncomputable section
namespace BestProbe

theorem plane {s h r X Y ε : ℝ} (hs : 0 < s)
    (split : X^2+Y^2=1) (b : s ≤ h+ε*Y)
    (positive : h^2 ≤ s*r) :
    (s^2-ε^2)*X^2 ≤ s*r := by
  have c := pow_le_pow_left₀ hs.le b 2
  have k := mul_le_mul_of_nonneg_right c (sq_nonneg X)
  have d := congrArg (fun j : ℝ => j*(h^2+ε^2*X^2)) split
  linarith only [k,d,positive,sq_nonneg (h*Y-ε*X^2)]

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  (S : V →L[ℂ] V) (Ω : V) (L : Submodule ℂ V)
def R (v : V) : ℝ := (inner ℂ v (S v)).re

theorem projection_value [FiniteDimensional ℂ L]
    (symm : ∀ v w, inner ℂ (S v) w = inner ℂ v (S w))
    (pos : ∀ v, 0 ≤ R S v)
    {ε : ℝ} (tail : ∀ y ∈ Lᗮ, ‖S y‖ ≤ ε*‖y‖)
    (v : V) (unit : ‖v‖=1) (hs : 0 < R S v) :
    ((R S v)^2-ε^2)*‖L.starProjection v‖^2 ≤ R S v * R S (L.starProjection v) := by
  let x := L.starProjection v
  let y := v-x
  have ym : y ∈ Lᗮ := Submodule.sub_starProjection_mem_orthogonal _
  have eq : x+y=v := add_sub_cancel _ _
  have o := Submodule.inner_right_of_mem_orthogonal (L.starProjection_apply_mem v) ym
  have u : ‖x‖^2+‖y‖^2=1 := by
    have n := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero x y o
    rw [eq,unit] at n
    simpa only [pow_two,one_mul] using n.symm
  let h := (inner ℂ x (S v)).re
  have b : R S v ≤ h+ε*‖y‖ := by
    have q := (Complex.re_le_norm (inner ℂ (S y) v)).trans
      ((norm_inner_le_norm (S y) v).trans (mul_le_mul_of_nonneg_right (tail y ym) (norm_nonneg _)))
    rw [unit,mul_one,symm] at q
    have spl : R S v = h + (inner ℂ y (S v)).re := by
      unfold R h
      rw [← Complex.add_re,← inner_add_left,eq]
    rw [spl]
    exact add_le_add_right q _
  have t : 0 ≤ h^2*R S v-2*h*R S v*h+(R S v)^2*R S x :=
    PositiveCompression.tested S symm pos v x h (R S v)
  have ph : h^2 ≤ R S v*R S x := by
    apply le_of_mul_le_mul_left _ hs
    linarith only [t]
  exact plane hs u b ph

def IsBest (p : V) : Prop := p ∈ L ∧ inner ℂ Ω p = 0 ∧ ‖p‖ = 1 ∧
  ∀ x ∈ L, inner ℂ Ω x = 0 → R S x ≤ R S p * ‖x‖^2

theorem attained [FiniteDimensional ℂ L]
    (live : ∃ x ∈ L, inner ℂ Ω x = 0 ∧ x ≠ 0) :
    ∃ p, IsBest S Ω L p := by
  let : FiniteDimensional ℝ L := FiniteDimensional.trans ℝ ℂ L
  let : ProperSpace L := FiniteDimensional.proper ℝ L
  let T := sphere (0:L) 1 ∩ {x : L | inner ℂ Ω x.val = 0}
  have normalize (x : V) (hx : x ∈ L) (hc : inner ℂ Ω x = 0) (nz : x ≠ 0) :
      ∃ y ∈ T, x = (‖x‖:ℂ) • y.val := by
    let y : L := ⟨(‖x‖:ℂ)⁻¹ • x, L.smul_mem _ hx⟩
    have ne : (‖x‖:ℂ) ≠ 0 := by exact_mod_cast (norm_ne_zero_iff.mpr nz)
    have id : (‖x‖:ℂ) • y.val = x := smul_inv_smul₀ ne x
    refine ⟨y,⟨?_,?_⟩,id.symm⟩
    · rw [mem_sphere_zero_iff_norm]
      change ‖(‖x‖:ℂ)⁻¹ • x‖ = 1
      rw [norm_smul,norm_inv,Complex.norm_of_nonneg (norm_nonneg _),inv_mul_cancel₀ (norm_ne_zero_iff.mpr nz)]
    · change inner ℂ Ω ((‖x‖:ℂ)⁻¹ • x) = 0
      rw [inner_smul_right,hc,mul_zero]
  obtain ⟨x,hx,hc,nz⟩ := live
  obtain ⟨y,hy,_⟩ := normalize x hx hc nz
  have compact : IsCompact T := (isCompact_sphere _ _).inter_right (isClosed_eq
    (continuous_const.inner continuous_subtype_val) continuous_const)
  have cont : Continuous (fun z : L => R S z.val) :=
    Complex.continuous_re.comp (continuous_subtype_val.inner (S.continuous.comp continuous_subtype_val))
  obtain ⟨p,hp,best⟩ := compact.exists_isMaxOn ⟨y,hy⟩ cont.continuousOn
  refine ⟨p.val,p.property,hp.2,mem_sphere_zero_iff_norm.mp hp.1,?_⟩
  intro z hz hc
  by_cases n : z=0
  · simp [n,R]
  obtain ⟨q,hq,id⟩ := normalize z hz hc n
  have t : R S q.val ≤ R S p.val := best hq
  have eq : R S z = ‖z‖^2 * R S q.val := by
    conv_lhs => rw [id]
    unfold R
    simp only [map_smul,inner_smul_left,inner_smul_right,Complex.conj_ofReal,
      Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
    ring
  rw [eq,mul_comm (R S p.val)]
  exact mul_le_mul_of_nonneg_left t (sq_nonneg _)

variable [CompleteSpace V]
/-- The same maximizer works against all centered unit inputs with
one-step Rayleigh value above the tail budget. -/
theorem one_probe (D : V →ₗ.[ℂ] V) {a m : ℝ} (ha : 0 < a) (hm : 0 < m)
    (phys : VacuumHamiltonian S a Ω D)
    (read : ProbeBridge.ReadsBand S D Ω L a m)
    (slow : ∃ v, inner ℂ Ω v = 0 ∧ ‖v‖ = 1 ∧ a*m/2 < R S v) :
    ∃ p, IsBest S Ω L p ∧
      ∀ v, inner ℂ Ω v = 0 → ‖v‖ = 1 → a*m/2 < R S v →
        R S v - (a*m/2)^2 / R S v ≤ R S p := by
  obtain ⟨vac,fd,tail,_⟩ := read
  have eps : 0 < a*m/2 := by positivity
  have sym := (ProbeBridge.symm_norm S D Ω ha phys).1
  have pos := ProbeBridge.positive_of_physical S D Ω ha phys
  have project (v : V) (hc : inner ℂ Ω v=0) (unit : ‖v‖=1) (h : a*m/2 < R S v) :
      inner ℂ Ω (L.starProjection v) = 0 ∧ L.starProjection v ≠ 0 := by
    have e := Submodule.inner_right_of_mem_orthogonal vac (Submodule.sub_starProjection_mem_orthogonal v)
    rw [inner_sub_right,hc,zero_sub,neg_eq_zero] at e
    refine ⟨e,?_⟩
    intro z
    have o : v ∈ Lᗮ := by
      simpa only [z,sub_zero] using Submodule.sub_starProjection_mem_orthogonal (K:=L) v
    have b := (Complex.re_le_norm (inner ℂ v (S v))).trans
      ((norm_inner_le_norm v (S v)).trans (mul_le_mul_of_nonneg_left (tail v o) (norm_nonneg v)))
    rw [unit,one_mul,mul_one] at b
    exact h.not_ge b
  obtain ⟨s,hs,norm,r⟩ := slow
  obtain ⟨cs,ns⟩ := project s hs norm r
  obtain ⟨p,best⟩ := attained S Ω L
    ⟨L.starProjection s,L.starProjection_apply_mem _,cs,ns⟩
  refine ⟨p,best,?_⟩
  intro v hc unit h
  obtain ⟨cen,nz⟩ := project v hc unit h
  have vs := eps.trans h
  have t := projection_value S L sym pos tail v unit vs
  have ub := best.2.2.2 _ (L.starProjection_apply_mem v) cen
  have strong := t.trans (mul_le_mul_of_nonneg_left ub vs.le)
  have k : R S v^2 - (a*m/2)^2 ≤ R S v * R S p := by
    apply le_of_mul_le_mul_right _ (sq_pos_of_pos (norm_pos_iff.mpr nz))
    rwa [mul_assoc]
  rw [sub_le_comm,le_div_iff₀ vs]
  linarith only [k]

#print axioms one_probe
#print axioms plane
#print axioms projection_value
#print axioms attained
end BestProbe

