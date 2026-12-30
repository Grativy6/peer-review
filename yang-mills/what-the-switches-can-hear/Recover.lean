import Orbit
/-! The absolute value is taken *after* orbit averaging. Continuous real
masks can approach this bound arbitrarily closely on every compact slice. -/
open MeasureTheory BothTurns AllAtOnce
noncomputable section
namespace Pool
set_option maxHeartbeats 1400000
variable {X : Type*} [Group X] [TopologicalSpace X] [IsTopologicalGroup X]
    [CompactSpace X] [T2Space X] [SecondCountableTopology X]
    [MeasurableSpace X] [BorelSpace X]
    (ν : Measure X) [IsProbabilityMeasure ν] [ν.IsMulLeftInvariant]

def Good (s : Set X) (f : X → ℝ) :=
  Continuous f ∧ (∀ x, |f x| ≤ 1) ∧ Fixed s f

def mass (s : Set X) (g : X → ℝ) := ∫ x, |avg s g x| ∂ν

theorem upper {s : Set X} {g f : X → ℝ} (cg : Continuous g) (hf : Good s f) :
    |∫ x, f x * g x ∂ν| ≤ mass ν s g := by
  rw [← project ν cg hf.1 hf.2.2]
  have c := smooth s cg
  apply abs_integral_le_integral_abs.trans
  apply integral_mono (int ν (hf.1.mul c).abs) (int ν c.abs)
  intro x
  simp only [Pi.mul_apply, abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg _) (hf.2.1 x)

theorem lower (s : Set X) {g : X → ℝ} (cg : Continuous g)
    {r : ℝ} (hr : r < 1) :
    ∃ f, Good s f ∧ r * mass ν s g ≤ ∫ x, f x * g x ∂ν := by
  have h0 : 0 ≤ mass ν s g := integral_nonneg fun _ => abs_nonneg _
  rcases h0.eq_or_lt with h|h
  · refine ⟨fun _ => 0, ⟨continuous_const, fun _ => by simp, fun _ _ _ => rfl⟩, ?_⟩
    simp [← h]
  let a := avg s g
  let ε := (1-r)*mass ν s g
  have pos : 0 < ε := mul_pos (sub_pos.mpr hr) h
  have ca : Continuous a := smooth s cg
  let f := fun x => a x / (|a x| + ε)
  have cp (x) : 0 < |a x| + ε := add_pos_of_nonneg_of_pos (abs_nonneg _) pos
  have cf : Continuous f := ca.div (ca.abs.add continuous_const) (fun x => (cp x).ne')
  have ok : Fixed s f := by
    intro k hk x
    unfold f a
    rw [stable s g k hk x]
  refine ⟨f, ⟨cf, ?_, ok⟩, ?_⟩
  · intro x
    unfold f
    rw [abs_div, abs_of_pos (cp x), div_le_one (cp x)]
    exact le_add_of_nonneg_right pos.le
  rw [← project ν cg cf ok]
  have lo (x) : |a x| - ε ≤ f x * a x := by
    unfold f
    rw [div_mul_eq_mul_div, le_div_iff₀ (cp x)]
    nlinarith [sq_abs (a x), sq_nonneg ε]
  have b := integral_mono (int ν (ca.abs.sub (continuous_const (y:=ε))))
    (int ν (cf.mul ca)) lo
  change (∫ x, |a x| - ε ∂ν) ≤ ∫ x, f x * a x ∂ν at b
  rw [integral_sub (int ν ca.abs) (int ν continuous_const),integral_const] at b
  simp only [probReal_univ,one_smul] at b
  change mass ν s g - (1-r)*mass ν s g ≤ ∫ x, f x * avg s g x ∂ν at b
  linarith only [b]

variable (Ω : C(X,ℂ)) (h : X)
def diff (l : X → ℝ) (x : X) := weight Ω x * (l x - l (h*x))

omit [ν.IsMulLeftInvariant] [T2Space X] [SecondCountableTopology X] [IsProbabilityMeasure ν] [CompactSpace X] [BorelSpace X] [IsTopologicalGroup X] in
theorem response (f l : X → ℝ) :
    swing ν Ω f h l = ∫ x, f x * diff Ω h l x ∂ν := by
  unfold swing diff
  simp_rw [mul_left_comm (f _), mul_assoc]

def visible (s : Set X) (F : C(X,ℂ)) :=
  mass ν s (diff Ω h (fun x => (F x).re)) ^ 2 +
  mass ν s (diff Ω h (fun x => (F x).im)) ^ 2

theorem bounds {s : Set X} {f : X → ℝ} (hf : Good s f) (F : C(X,ℂ)) :
    signal ν Ω f h F ≤ visible ν Ω h s F := by
  have each {l : X → ℝ} (c : Continuous l) :
      swing ν Ω f h l ^ 2 ≤ mass ν s (diff Ω h l) ^ 2 := by
    rw [response, ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (upper ν
      ((wc Ω).mul (c.sub (c.comp (continuous_const.mul continuous_id)))) hf) 2
  exact add_le_add (each (by fun_prop)) (each (by fun_prop))

theorem recover (s : Set X) (F : C(X,ℂ)) {r : ℝ} (h0 : 0 ≤ r) (hr : r < 1) :
    ∃ f, Good s f ∧ r^2 * visible ν Ω h s F ≤ 2 * signal ν Ω f h F := by
  have each {l : X → ℝ} (c : Continuous l) :
      ∃ f, Good s f ∧ r^2 * mass ν s (diff Ω h l)^2 ≤ swing ν Ω f h l ^ 2 := by
    have cg : Continuous (diff Ω h l) :=
      (wc Ω).mul (c.sub (c.comp (continuous_const.mul continuous_id)))
    obtain ⟨f,hf,v⟩ := lower ν s cg hr
    refine ⟨f,hf,?_⟩
    rw [response, ← mul_pow]
    exact pow_le_pow_left₀ (mul_nonneg h0 (integral_nonneg fun _ => abs_nonneg _)) v 2
  let u := fun x => (F x).re
  let v := fun x => (F x).im
  rcases le_total (mass ν s (diff Ω h v)^2) (mass ν s (diff Ω h u)^2) with a|a
  · obtain ⟨f,hf,b⟩ := each (l:=u) (by unfold u; fun_prop)
    refine ⟨f,hf,?_⟩
    unfold signal visible
    linarith only [mul_le_mul_of_nonneg_left a (sq_nonneg r),b,sq_nonneg (swing ν Ω f h v)]
  · obtain ⟨f,hf,b⟩ := each (l:=v) (by unfold v; fun_prop)
    refine ⟨f,hf,?_⟩
    unfold signal visible
    linarith only [mul_le_mul_of_nonneg_left a (sq_nonneg r),b,sq_nonneg (swing ν Ω f h u)]

#print axioms upper
#print axioms lower
#print axioms response
#print axioms bounds
#print axioms recover
end Pool
