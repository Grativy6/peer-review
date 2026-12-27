import Reversible
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Topology.MetricSpace.Pseudo.Constructions

/-! Scope checks. The band and the display are separate reviewer experiments.
    Neither is part of the source specification. -/
noncomputable section
open Function Monolithic102
namespace Origin.Lift

/-- On a finite memory set a reversible orbit cannot enter a periodic
    visible orbit from a transient zero. It suffices to follow just one start. -/
theorem finite_implies_no_return {B : Type} [Finite B] (b : B) {a q : ℝ}
    (ha : a ≠ 0) (hq : q ≠ 0) (U : ME073.ReversibleEvolution (ℝ × B))
    (hz : ∀ n : ℕ, (U.forward^[n] (0,b)).1 = (step a q)^[n] 0) : NoReturn a := by
  intro p hperiod
  let t (i : ℕ) := (p+1)*i+1
  let z (n : ℕ) := U.forward^[n] (0,b)
  have at_q (i : ℕ) : (z (t i)).1 = a*q := by
    unfold z t
    rw [hz, all_steps ha hq, pow_succ, pow_mul, hperiod]
    simp [start]
  have distinct (m n : ℕ) (lt : m < n) (h : z m = z n) : False := by
    obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_lt lt
    have hinj : Injective U.forward := LeftInverse.injective U.backward_forward
    unfold z at h
    rw [show n = m+(k+1) by omega, iterate_add_apply] at h
    have e := congrArg Prod.fst (hinj.iterate m h)
    rw [hz, all_steps ha hq] at e
    exact mul_ne_zero (pow_ne_zero _ ha) (start_ne hq _) e.symm
  obtain ⟨i,j,ne,e⟩ := Finite.exists_ne_map_eq_of_infinite (fun i : ℕ => (z (t i)).2)
  have eq : z (t i) = z (t j) := Prod.ext ((at_q i).trans (at_q j).symm) e
  have mono : StrictMono t := by
    intro r s hrs
    exact Nat.add_lt_add_right (Nat.mul_lt_mul_of_pos_left hrs (Nat.succ_pos p)) 1
  rcases lt_or_gt_of_ne ne with h | h
  · exact distinct _ _ (mono h) eq
  · exact distinct _ _ (mono h) eq.symm

/-- Exact existence criterion for one fixed autonomous reversible map and
    a fixed initial memory value, observed for an unbounded number of steps. -/
theorem iff_finite {a q : ℝ} (ha : a ≠ 0) (hq : q ≠ 0) :
    (∃ (B : Type) (_ : Finite B) (b : B) (U : ME073.ReversibleEvolution (ℝ × B)),
       ∀ (x : ℝ) (n : ℕ), (U.forward^[n] (x,b)).1 = (step a q)^[n] x) ↔
      NoReturn a := by
  constructor
  · rintro ⟨B, hB, b, U, h⟩
    exact finite_implies_no_return b ha hq U (h 0)
  · intro hn
    exact ⟨Bool,inferInstance,false,evolution a q ha,projects ha hq hn⟩

theorem discontinuous {a q : ℝ} (ha : a ≠ 0) (hq : q ≠ 0) :
    ¬ ContinuousAt (step a q) 0 := by
  intro h
  have ne := mul_ne_zero ha hq
  obtain ⟨r,hr,hclose⟩ := Metric.continuousAt_iff.mp h |a*q| (abs_pos.mpr ne)
  have near (x : ℝ) (hx : x ≠ 0) (hxr : |x| < r) : |a*x-a*q| < |a*q| := by
    have b := hclose (x := x) (by simpa [Real.dist_eq] using hxr)
    simpa [Real.dist_eq, apply_step, start, hx] using b
  have pos : 0 < r / 2 := by linarith
  have half : |r/2| < r := by rw [abs_of_pos pos]; linarith
  have l := abs_lt.mp (near (r/2) pos.ne' half)
  have u := abs_lt.mp (near (-(r/2)) (neg_ne_zero.mpr pos.ne') (by rwa [abs_neg]))
  rcases lt_or_gt_of_ne ne with n | p
  · rw [abs_of_neg n] at l u
    linarith
  · rw [abs_of_pos p] at l u
    linarith

/-- Even unbounded memory cannot supply all three continuity hypotheses. -/
theorem no_continuous_lift {B : Type} [TopologicalSpace B] {a q : ℝ}
    (ha : a ≠ 0) (hq : q ≠ 0) (encode : ℝ → B) (advance : B → B)
    (read : B → ℝ) (hi : Continuous encode) (hu : Continuous advance) (ho : Continuous read)
    (agrees : ∀ x, read (advance (encode x)) = step a q x) : False := by
  have e : read ∘ advance ∘ encode = step a q := funext agrees
  have h := ho.comp (hu.comp hi)
  rw [e] at h
  exact discontinuous ha hq h.continuousAt

def band (a q eps x : ℝ) := if |x| ≤ eps then a*q else a*x

/-- If a whole nondegenerate interval triggers the same reset, exact recovery
    of the original real input is impossible with finitely many tags. -/
theorem band_needs_infinite {B : Type} [Finite B] (a q : ℝ) {eps : ℝ}
    (he : 0 < eps) (tag : ℝ → B) :
    ¬ ∃ d : ℝ → B → ℝ, ∀ x, d (band a q eps x) (tag x) = x := by
  rintro ⟨d,h⟩
  let x (n : ℕ) := eps / ((n:ℝ)+1)
  have den (n : ℕ) : 0 < (n:ℝ)+1 := by positivity
  have inside (n : ℕ) : band a q eps (x n) = a*q := by
    have eq : |x n| ≤ eps := by
      rw [abs_of_pos (div_pos he (den n))]
      exact div_le_self he.le (by simp)
    exact if_pos eq
  obtain ⟨i,j,ne,e⟩ := Finite.exists_ne_map_eq_of_infinite (fun n => tag (x n))
  have hi := h (x i)
  have hj := h (x j)
  change tag (x i) = tag (x j) at e
  rw [inside,e] at hi
  rw [inside] at hj
  have hx := hi.symm.trans hj
  have hmul := (div_eq_div_iff (den i).ne' (den j).ne').mp hx
  have hcast : (i:ℝ) = j := by linarith [mul_left_cancel₀ he.ne' hmul]
  exact ne (by exact_mod_cast hcast)

/-- If only the display rounds to zero, it cannot even tell the observer
    whether the exact input was zero. This is not the band-reset model. -/
def display (eps x : ℝ) := if |x| ≤ eps then 0 else x

theorem zero_display {eps : ℝ} (he : 0 < eps) :
    ¬ ∃ d : ℝ → Bool, ∀ x, d (display eps x) = used x := by
  rintro ⟨d,h⟩
  have hz := h 0
  have hp := h eps
  simp [display,used,he.le] at hz
  simp [display,used,he.ne',abs_of_pos he] at hp
  simp [hz] at hp

theorem last_flag_fails {a q : ℝ} (ha : a ≠ 0) (hq : q ≠ 0) (n : ℕ) (x : ℝ) :
    used (tail a q x n) = false := by
  rw [tail, all_steps ha hq]
  exact if_neg (mul_ne_zero (pow_ne_zero _ ha) (start_ne hq x))

#print axioms finite_implies_no_return
#print axioms iff_finite
#print axioms discontinuous
#print axioms no_continuous_lift
#print axioms band_needs_infinite
#print axioms zero_display
#print axioms last_flag_fails
end Origin.Lift
