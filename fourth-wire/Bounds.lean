import Faces
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity

/-! Equal copy error p, voter inversion e. All triples have the indicated
product distributions. t is the probability that all four fail. -/
noncomputable section
namespace Voter

def panel (p e t : ℝ) := shift (product p p p e) (t-p^3*e)

theorem panel_same (p e t : ℝ) : Same (panel p e t) (product p p p e) := same_shift ..

theorem all_four (p e t : ℝ) : panel p e t true true true true = t := by
  norm_num [panel,shift,product,alt,parity,mass]
  ring

theorem recover {s : Table} {p e : ℝ} (h : Same s (product p p p e)) :
    s = panel p e (s true true true true) := by
  have a : product p p p e true true true true = p^3*e := by
    change p*p*p*e = p^3*e
    ring
  unfold panel
  exact h.classify.trans (by rw [a])

theorem panel_risk (p e t : ℝ) : risk (panel p e t) = formula p e + 4*(t-p^3*e) := by
  rw [panel,effect,equation_nine]

theorem endpoints {p e t : ℝ} (h : Law (panel p e t)) : 0 ≤ t ∧ t ≤ p^2*e := by
  have lo := h.1 true true true true
  have hi := h.1 false true true true
  rw [all_four] at lo
  norm_num [panel,shift,alt,parity,product,mass] at hi
  exact ⟨lo,by linarith⟩

theorem min_mass {p : ℝ} (half : p ≤ 1/2) (i : Bool) : p ≤ mass p i := by
  cases i <;> simp [mass]
  linarith

theorem min_odd {p e : ℝ} (ep : 0 ≤ e) (le : e ≤ p) (hp : p ≤ 1/2)
    (a b c v : Bool) (h : parity a b c v = true) :
    p^2*(1-p)*e ≤ product p p p e a b c v := by
  have pp := ep.trans le
  have mp := min_mass hp
  have mv := min_mass (le.trans hp)
  have ha := mp a
  have hb := mp b
  have hc := mp c
  have he := mv v
  have a0 := pp.trans ha
  have b0 := pp.trans hb
  have c0 := pp.trans hc
  have v0 := ep.trans he
  have one : 0 ≤ 1-p := by linarith
  unfold product
  by_cases hv : v = false
  · subst v
    calc
      _ ≤ p*p*p*mass e false := by
        simp only [mass, Bool.false_eq_true, ↓reduceIte]
        linarith [mul_nonneg (sq_nonneg p) (sub_nonneg.mpr le)]
      _ ≤ _ := by gcongr
  by_cases h1 : a = false
  · rw [h1,show p^2*(1-p)*e = mass p false*p*p*e by change _ = (1-p)*p*p*e;ring]
    have hh := pp.trans (mp false)
    gcongr
  by_cases h2 : b = false
  · rw [h2,show p^2*(1-p)*e = p*mass p false*p*e by change _ = p*(1-p)*p*e;ring]
    have hh := pp.trans (mp false)
    gcongr
  have h3 : c = false := by
    cases a <;> cases b <;> cases c <;> cases v <;> simp_all [parity]
  rw [h3,show p^2*(1-p)*e = p*p*mass p false*e by change _ = p*p*(1-p)*e;ring]
  have hh := pp.trans (mp false)
  gcongr

theorem feasible {p e t : ℝ} (ep : 0 ≤ e) (le : e ≤ p) (hp : p ≤ 1/2) :
    Law (panel p e t) ↔ 0 ≤ t ∧ t ≤ p^2*e := by
  refine ⟨endpoints,?_⟩
  rintro ⟨lo,hi⟩
  refine ⟨?_,(panel_same p e t).total_eq.trans (product_total ..)⟩
  intro a b c v
  unfold panel shift alt
  split
  next h => linarith [min_odd ep le hp a b c v h]
  next =>
    have pp := ep.trans le
    have ha := min_mass hp a
    have hb := min_mass hp b
    have hc := min_mass hp c
    have hv := min_mass (le.trans hp) v
    have m : p^3*e ≤ product p p p e a b c v := by
      have a0 := pp.trans ha
      have b0 := pp.trans hb
      have c0 := pp.trans hc
      have v0 := ep.trans hv
      unfold product
      rw [show p^3 = p*p*p by ring]
      gcongr
    linarith

def Assured (p e : ℝ) : Prop :=
  ∀ w : Table, Law w → Same w (product p p p e) → risk w < p

theorem worst (p e : ℝ) : risk (panel p e (p^2*e)) = e+(3-2*e)*p^2-2*p^3 := by
  rw [panel_risk,formula];ring

theorem assured_iff {p e : ℝ} (ep : 0 ≤ e) (le : e ≤ p) (hp : p ≤ 1/2) :
    Assured p e ↔ e*(1-2*p^2) < p*(1-p)*(1-2*p) := by
  have mx := worst p e
  constructor
  · intro good
    have valid : Law (panel p e (p^2*e)) :=
      (feasible ep le hp).mpr ⟨mul_nonneg (sq_nonneg _) ep,le_rfl⟩
    linarith [good _ valid (panel_same ..)]
  · intro lt s law h
    have id := recover h
    rw [id] at law ⊢
    have high := (endpoints law).2
    rw [panel_risk,formula]
    linarith

theorem two_cutoffs {e : ℝ} (ep : 0 ≤ e) (le : e ≤ 1/4) :
    (formula (1/4) e < 1/4 ↔ e < 3/22) ∧ (Assured (1/4) e ↔ e < 3/28) := by
  rw [assured_iff ep le (by norm_num),formula]
  constructor <;> constructor <;> intro h <;> linarith

#print axioms panel_same
#print axioms all_four
#print axioms recover
#print axioms panel_risk
#print axioms endpoints
#print axioms min_odd
#print axioms feasible
#print axioms worst
#print axioms assured_iff
#print axioms two_cutoffs
end Voter
