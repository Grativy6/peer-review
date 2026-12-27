import Transfer

/-! Parameter feasibility for one active response with worst-case
translation rank four and growth exponent one half. The variable p is
the requested precision exponent in Q^(-p), m is degree plus one.
J+m derivatives are available. This is a frontier for this proof recipe. -/
noncomputable section
open Filter
namespace TraceWindow

def Plan (ε p m J : ℝ) : Prop :=
  ∃ η σ θ δ : ℝ, 0 < η ∧ η < 1 ∧ 0 < σ ∧ σ < 1 ∧ 0 < θ ∧
    0 < δ ∧ δ < η ∧ 2*η+4*θ < σ ∧ η/2+σ < ε ∧
    p*σ ≤ m*(η-δ) ∧ 1/2 < ε+δ*(J+1)

theorem planning {ε p m J : ℝ} (hp : 0 < p) (hm : 0 < m)
    (hj : 0 ≤ J) (he : 0 < ε) (eh : ε < 1/2) :
    Plan ε p m J ↔ 2*p < m ∧ 5*m*(1/2-ε) < 2*ε*(m-2*p)*(J+1) := by
  have j : 0 < J+1 := by linarith
  constructor
  · rintro ⟨η,σ,θ,δ,a,_,_,_,b,c,_,d,e,f,g⟩
    have strict : 2*η < σ := by linarith
    have k : m*δ < (m-2*p)*η := by
      linarith [mul_lt_mul_of_pos_left strict hp]
    have lt : 2*p < m := by
      by_contra! h
      linarith [mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) a.le,mul_pos hm c]
    have hη : 5*η < 2*ε := by linarith
    have q : 5*m*δ < 2*ε*(m-2*p) := by
      linarith [mul_lt_mul_of_pos_left hη (sub_pos.mpr lt)]
    exact ⟨lt,by linarith [mul_lt_mul_of_pos_right q j,
      mul_lt_mul_of_pos_left g hm]⟩
  · rintro ⟨lt,room⟩
    have r := sub_pos.mpr lt
    have ds : (1/2-ε)/(J+1) < (2*ε*(m-2*p))/(5*m) := by
      rw [div_lt_div_iff₀ j (by positivity)];linarith
    obtain ⟨δ,dl,du⟩ := exists_between ds
    have δ0 := lt_trans (div_pos (sub_pos.mpr eh) j) dl
    rw [div_lt_iff₀ j] at dl
    rw [lt_div_iff₀ (by positivity)] at du
    have es : m*δ/(m-2*p) < 2*ε/5 := by
      rw [div_lt_div_iff₀ r (by norm_num)];linarith
    obtain ⟨η,lo,hi⟩ := exists_between es
    have η0 := lt_trans (div_pos (mul_pos hm δ0) r) lo
    rw [div_lt_iff₀ r] at lo
    have δη : δ < η := by
      by_contra! contra
      linarith [mul_le_mul_of_nonneg_left contra hm.le,mul_pos hp η0]
    have ss : 2*η < min (ε-η/2) (m*(η-δ)/p) := by
      apply lt_min
      · linarith
      · rw [lt_div_iff₀ hp];linarith
    obtain ⟨σ,sl,su⟩ := exists_between ss
    obtain ⟨u,v⟩ := lt_min_iff.mp su
    rw [lt_div_iff₀ hp] at v
    exact ⟨η,σ,(σ-2*η)/8,δ,η0,by linarith,by linarith,by linarith,by linarith,
      δ0,δη,by linarith,by linarith,by linarith,by linarith⟩

theorem quadratic_budget (J : ℕ) : Plan (1/100) 1 3 J ↔ 367 ≤ J := by
  rw [planning (by norm_num) (by norm_num) (by positivity) (by norm_num) (by norm_num)]
  constructor
  · intro a
    by_contra! h
    have z : (J:ℝ) ≤ 366 := by exact_mod_cast (show J ≤ 366 by omega)
    linarith [a.2]
  · intro h
    have z : (367:ℝ) ≤ J := by exact_mod_cast h
    exact ⟨by norm_num,by linarith⟩

theorem quartic_budget (J : ℕ) : Plan (1/100) 2 5 J ↔ 612 ≤ J := by
  rw [planning (by norm_num) (by norm_num) (by positivity) (by norm_num) (by norm_num)]
  constructor
  · intro a
    by_contra! h
    have z : (J:ℝ) ≤ 611 := by exact_mod_cast (show J ≤ 611 by omega)
    linarith [a.2]
  · intro h
    have z : (612:ℝ) ≤ J := by exact_mod_cast h
    exact ⟨by norm_num,by linarith⟩

/-- The compact-window result in the real scalar model once the
appropriate graph estimate is available. The graph exponents are fixed
before X and before any test is chosen. -/
theorem at_one_percent :
    ∃ η σ θ : ℝ, 0 < η ∧ η < 1 ∧ 0 < σ ∧ σ < 1 ∧ 0 < θ ∧
      2*η+4*θ < σ ∧ η/2+σ < 1/100 ∧
      ∀ C D : ℝ, 0 < D → ∀ᶠ X : ℝ in atTop, ∀ f : ℝ → ℝ,
        Smooth f → Cap f 367 X η C → GraphBound f 367 X η σ D →
          |f 0| < X^((1:ℝ)/100) := by
  obtain ⟨η,σ,θ,δ,a,b,c,d,e,p,q,h,g,u,v⟩ := (quadratic_budget 367).mpr le_rfl
  refine ⟨η,σ,θ,a,b,c,d,e,h,g,fun C D hD => ?_⟩
  exact transfer (J:=367) p q (by linarith) v g (by norm_num) hD

#print axioms planning
#print axioms quadratic_budget
#print axioms quartic_budget
#print axioms at_one_percent
end TraceWindow
