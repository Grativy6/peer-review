import OneFunction
/-!
Hold the measured functions fixed when testing a constant. Any
identification of these data as Gaussian bridge averages has to
be supplied separately. We never infer that identification from a cap.
-/
open Set Filter Real YM.PhysicalTime YM.Wilson YM.Mosco YM.OperatorForm
open scoped Topology InnerProductSpace
noncomputable section
namespace PairScale

structure Probe (X Y : Type*) where
  A : ℝ → ℝ
  E : ℝ → ℝ
  sum : X
  observable : ℝ → X
  gradient : ℝ → Y

variable {X Y H : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]

def Certified (T : H →L[ℂ] H) (a β : ℝ) (z : H) (b : Probe X Y) (C : ℝ) : Prop :=
  let v := (T ^ ⌈1/a⌉₊) z
  OneFunction.Data (‖v‖^2) (inner ℂ v (T v)).re (‖T v‖^2) β C
    b.A b.E b.sum b.observable b.gradient

theorem finite [CompleteSpace H] (T : H →L[ℂ] H) (z : H) {a β m C : ℝ}
    (ha : 0 < a) (hm : 0 < m)
    (phys : ∃ ω : H, ∃ D : H →ₗ.[ℂ] H, VacuumHamiltonian T a ω D)
    {b : Probe X Y} (cert : Certified T a β z b C) (size : m*a*(1+β*C) ≤ 1) :
    TurnBack.returnAt T z ⌈2/a⌉₊ ≤ TurnBack.returnAt T z ⌈1/a⌉₊ * exp (-m*(1-a)) := by
  apply PairedRate.late_cap T z ha hm phys
  unfold Certified at cert
  dsimp only at cert
  exact (OneFunction.sharp cert).trans (mul_le_mul_of_nonneg_right
    (PairedRate.price (mul_nonneg cert.coupling.le cert.static) size) (sq_nonneg _))

variable {V J K : ℕ → Type*} [∀ i, NormedAddCommGroup (V i)]
    [∀ i, InnerProductSpace ℂ (V i)] [∀ i, CompleteSpace (V i)]
    [∀ i, NormedAddCommGroup (J i)] [∀ i, InnerProductSpace ℝ (J i)] [∀ i, CompleteSpace (J i)]
    [∀ i, NormedAddCommGroup (K i)] [∀ i, InnerProductSpace ℝ (K i)] [∀ i, CompleteSpace (K i)]
    (T : ∀ i, V i →L[ℂ] V i) (a β : ℕ → ℝ)
    (ha : ∀ i, 0 < a i) (az : Tendsto a atTop (𝓝 0))
    (phys : ∀ i, ∃ ω : V i, ∃ D : V i →ₗ.[ℂ] V i, VacuumHamiltonian (T i) (a i) ω D)
    (z : ∀ i, V i) (b : ∀ i, Probe (J i) (K i))

include ha az phys in
theorem cap {u v m : ℝ} (hm : 0 < m)
    (one : Tendsto (Later.read T a z 1) atTop (𝓝 u))
    (two : Tendsto (Later.read T a z 2) atTop (𝓝 v))
    (test : ∃ᶠ i in atTop, ∃ C : ℝ, Certified (T i) (a i) (β i) (z i) (b i) C ∧
      m*a i*(1+β i*C) ≤ 1) :
    v ≤ u * exp (-m) := by
  have p : Tendsto (fun i => exp (-m*(1-a i))) atTop (𝓝 (exp (-m))) := by
    simpa using ((az.const_sub 1).const_mul (-m)).rexp
  apply le_of_tendsto_of_tendsto_of_frequently two (one.mul p)
  apply test.mono
  rintro i ⟨C,t,h⟩
  exact finite (T i) (z i) (ha i) hm (phys i) t h

include ha az phys in
theorem overspend {u v m : ℝ} (hm : 0 < m)
    (one : Tendsto (Later.read T a z 1) atTop (𝓝 u))
    (two : Tendsto (Later.read T a z 2) atTop (𝓝 v))
    (fail : u * exp (-m) < v) :
    ∀ᶠ i in atTop, ∀ C : ℝ, Certified (T i) (a i) (β i) (z i) (b i) C →
      1/m - a i < a i * β i * C := by
  have h : ¬ ∃ᶠ i in atTop, ∃ C : ℝ,
      Certified (T i) (a i) (β i) (z i) (b i) C ∧ m*a i*(1+β i*C) ≤ 1 :=
    fun t => (not_le_of_gt fail) (cap T a β ha az phys z b hm one two t)
  push Not at h
  filter_upwards [h] with i hi
  intro C hc
  rw [sub_lt_iff_lt_add,div_lt_iff₀ hm]
  linarith only [hi C hc]

variable {D : Type*} [AddCommGroup D] [Module ℂ D]
    (p : PositiveForm D) (L : ℝ → D →ₗ[ℂ] D) (o : D)
    (M : p.Space →ₗ.[ℂ] p.Space) (sa : IsSelfAdjoint M)
    (nn : ∀ u : M.domain, 0 ≤ (inner ℂ u.val (M u)).re)
    (unit : p.q o o = 1) (ker : M.ker = ℂ ∙ p.insert o)
    (act : ∀ t, 0 ≤ t → ∀ y, heatFlow M sa nn t (p.insert y) = p.insert (L t y))
    (A : Set D) (dense : p.FormDense A)
    (live : ∃ x : D, 0 < p.connectedValue L o x 1)
    (Z : D → ∀ i, V i) (B : D → ∀ i, Probe (J i) (K i))
    (one : ∀ x ∈ A, Tendsto (Later.read T a (Z x) 1) atTop (𝓝 (p.connectedValue L o x 1)))
    (two : ∀ x ∈ A, Tendsto (Later.read T a (Z x) 2) atTop (𝓝 (p.connectedValue L o x 2)))

include ha az phys unit ker act dense live one two
theorem common {m : ℝ} (hm : 0 < m)
    (test : ∀ x ∈ A, 0 < p.connectedValue L o x 2 →
      ∃ᶠ i in atTop, ∃ C : ℝ, Certified (T i) (a i) (β i) (Z x i) (B x i) C ∧
        m*a i*(1+β i*C) ≤ 1) :
    ContinuumSpectralConclusion M sa (heatFlow M sa nn) (p.insert o) m := by
  apply (Later.two p L o M sa nn unit ker act A dense m hm live).mpr
  intro x hx
  by_cases nz : 0 < p.connectedValue L o x 2
  · exact cap T a β ha az phys (Z x) (B x) hm (one x hx) (two x hx) (test x hx nz)
  have u : 0 ≤ p.connectedValue L o x 1 := by
    rw [PhysicalCap.centering p L o M sa nn unit ker act _ _ zero_le_one,
      PhysicalCap.half (ShortTime.heat_law M sa nn) _ _ zero_le_one]
    exact sq_nonneg _
  exact (le_of_not_gt nz).trans (mul_nonneg u (exp_pos _).le)

theorem fixed_word {m : ℝ} (hm : 0 < m)
    (bad : ¬ ContinuumSpectralConclusion M sa (heatFlow M sa nn) (p.insert o) m) :
    ∃ x ∈ A, ∀ᶠ i in atTop, ∀ C : ℝ, Certified (T i) (a i) (β i) (Z x i) (B x i) C →
      1/m-a i < a i*β i*C := by
  rw [Later.two p L o M sa nn unit ker act A dense m hm live] at bad
  push Not at bad
  obtain ⟨x,hx,ob⟩ := bad
  exact ⟨x,hx,overspend T a β ha az phys (Z x) (B x) hm (one x hx) (two x hx) ob⟩

#print axioms finite
#print axioms cap
#print axioms overspend
#print axioms common
#print axioms fixed_word
end PairScale

