import Flight

/-!
A sufficient update test for the ORIGINAL a β C. Neither the price
nor a spectral gap is an input. Motion of the original single-end
signal must be proved separately. The cutoff can depend on the word.
-/
open Filter Set YM.Wilson YM.PhysicalTime YM.OperatorForm YM.Mosco
open scoped InnerProductSpace Topology
noncomputable section
namespace Refresh

section Fixed
variable {H J K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup J] [InnerProductSpace ℝ J] [CompleteSpace J]
    [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]

def Motion (L : Type*) [NormedAddCommGroup L] [InnerProductSpace ℝ L] [CompleteSpace L]
    (T : H →L[ℂ] H) (a β : ℝ) (z : H) (p : PairScale.Probe J K) (d τ : ℝ) : Prop :=
  ∃ f : J, Record (‖hot T a z‖^2) (ret T a z) (‖T (hot T a z)‖^2) β p f ∧
    ∃ (s : ℝ) (u : Flight (avg p.observable) (avg p.gradient) L s),
      a*β*s^2 ≤ τ ∧ d*‖f‖ ≤ ‖u.y f-u.x f‖

end Fixed

variable {V J K : ℕ → Type*} [∀ i, NormedAddCommGroup (V i)]
    [∀ i, InnerProductSpace ℂ (V i)] [∀ i, CompleteSpace (V i)]
    [∀ i, NormedAddCommGroup (J i)] [∀ i, InnerProductSpace ℝ (J i)] [∀ i, CompleteSpace (J i)]
    [∀ i, NormedAddCommGroup (K i)] [∀ i, InnerProductSpace ℝ (K i)] [∀ i, CompleteSpace (K i)]
    (L : ℕ → Type*) [∀ i, NormedAddCommGroup (L i)] [∀ i, InnerProductSpace ℝ (L i)]
    [∀ i, CompleteSpace (L i)]
    (T : ∀ i, V i →L[ℂ] V i) (a β : ℕ → ℝ)
    (ha : ∀ i, 0 < a i) (az : Tendsto a atTop (𝓝 0))
    (phys : ∀ i, ∃ ω : V i, ∃ D : V i →ₗ.[ℂ] V i, VacuumHamiltonian (T i) (a i) ω D)
    (z : ∀ i, V i) (b : ∀ i, PairScale.Probe (J i) (K i))
include ha az phys

omit [∀ i, CompleteSpace (K i)] in
theorem scale {u w d τ M : ℝ} (hw : 0 < w)
    (one : Tendsto (Later.read T a z 1) atTop (𝓝 u))
    (two : Tendsto (Later.read T a z 2) atTop (𝓝 w))
    (hd : 0 < d) (ht : 0 < τ) (cost : τ/d^2 < M) :
    ∀ᶠ i in atTop, Motion (L i) (T i) (a i) (β i) (z i) (b i) d τ →
      ∃ C : ℝ, PairScale.Certified (T i) (a i) (β i) (z i) (b i) C ∧
        a i*β i*C < M ∧ a i*(1+β i*C) < M := by
  have hm : 0 < M := (show 0 < τ/d^2 by positivity).trans cost
  have h : (1/M)*τ < d^2 := by
    rw [one_div,inv_mul_eq_div,div_lt_iff₀ hm,mul_comm]
    exact (div_lt_iff₀ (by positivity : 0 < d^2)).mp cost
  obtain ⟨ε,he,ok,low⟩ := small_tolerance hd h
  rw [one_div,inv_mul_eq_div,div_lt_iff₀ hm,one_mul] at low
  filter_upwards [steady T a ha az phys z hw one two he,
    az.eventually (gt_mem_nhds (sub_pos.mpr low))] with i late small
  rintro ⟨f,rec,s,p,dist,move⟩
  have payoff := price rec late.1 (ha i) ht he ok late.2 p dist move
  refine ⟨factor d τ ε/(a i*β i),payoff,?_,?_⟩
  · rwa [mul_div_cancel₀ _ (mul_pos (ha i) rec.coupling).ne']
  · rw [mul_add,mul_one,← mul_assoc,mul_div_cancel₀ _ (mul_pos (ha i) rec.coupling).ne']
    linarith only [small]

variable {D : Type*} [AddCommGroup D] [Module ℂ D]
    (p : PositiveForm D) (U : ℝ → D →ₗ[ℂ] D) (o : D)
    (H : p.Space →ₗ.[ℂ] p.Space) (sa : IsSelfAdjoint H)
    (nn : ∀ u : H.domain, 0 ≤ (inner ℂ u.val (H u)).re)
    (unit : p.q o o = 1) (ker : H.ker = ℂ ∙ p.insert o)
    (act : ∀ t, 0 ≤ t → ∀ y, heatFlow H sa nn t (p.insert y) = p.insert (U t y))
    (A : Set D) (dense : p.FormDense A)
    (live : ∃ x : D, 0 < p.connectedValue U o x 1)
    (Z : D → ∀ i, V i) (B : D → ∀ i, PairScale.Probe (J i) (K i))
    (one : ∀ x ∈ A, Tendsto (Later.read T a (Z x) 1) atTop (𝓝 (p.connectedValue U o x 1)))
    (two : ∀ x ∈ A, Tendsto (Later.read T a (Z x) 2) atTop (𝓝 (p.connectedValue U o x 2)))

include unit ker act dense live one two in
theorem common {m d τ : ℝ} (hm : 0 < m) (hd : 0 < d) (ht : 0 < τ) (size : m*τ < d^2)
    (mix : ∀ x ∈ A, 0 < p.connectedValue U o x 2 →
      ∃ᶠ i in atTop, Motion (L i) (T i) (a i) (β i) (Z x i) (B x i) d τ) :
    ContinuumSpectralConclusion H sa (heatFlow H sa nn) (p.insert o) m := by
  apply PairScale.common T a β ha az phys p U o H sa nn unit ker act A dense live Z B one two hm
  intro x hx hw
  have lim : τ/d^2 < 1/m := by
    rw [div_lt_div_iff₀ (by positivity : 0 < d^2) hm,one_mul,mul_comm]
    exact size
  have s := scale L T a β ha az phys (Z x) (B x) hw (one x hx) (two x hx) hd ht lim
  apply ((mix x hx hw).and_eventually s).mono
  intro i t
  obtain ⟨C,cert,_,bd⟩ := t.2 t.1
  refine ⟨C,cert,?_⟩
  have h := (lt_div_iff₀ hm).mp bd
  linarith only [h]

#print axioms scale
#print axioms common
end Refresh

