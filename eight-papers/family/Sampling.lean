import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Paper 2, Corollary 13.13. Normalize time by dividing by 2π.
An integer phase difference means equality of the two scalar phasors.
These tests concern individual frequencies, not the whole spectral sum. -/
noncomputable section
namespace Sampling

def tick (n : ℕ) : ℝ := n + Real.sqrt 2 * (n:ℝ)^2
def aligns (w : ℝ) (n : ℕ) : Prop := ∃ i : ℤ, w*tick n = i

theorem irr (a b : ℤ) (h : Real.sqrt 2 * (a:ℝ) = b) : a = 0 ∧ b = 0 := by
  have z : a = 0 := by
    by_contra hn
    exact irrational_sqrt_two.ne_rational b a ((eq_div_iff (by exact_mod_cast hn : (a:ℝ) ≠ 0)).mpr h)
  subst a
  simp at h
  exact ⟨rfl,by exact_mod_cast h.symm⟩

theorem two_ticks {w : ℝ} {n m : ℕ} (hn : 0 < n) (hm : n < m)
    (left : aligns w n) (right : aligns w m) : w = 0 := by
  obtain ⟨k,hk⟩ := left
  obtain ⟨l,hl⟩ := right
  have pair := irr (k*m^2-l*n^2) (l*n-k*m) (by
    push_cast
    rw [← hk,← hl]
    unfold tick;ring)
  have eq : k*(m:ℤ)*((m:ℤ)-n)=0 := by
    have a := congrArg (fun v : ℤ => v*n) pair.2
    linarith [pair.1]
  have km : (m:ℤ) ≠ 0 := by omega
  have df : (m:ℤ)-n ≠ 0 := by omega
  have hz := (mul_eq_zero.mp ((mul_eq_zero.mp eq).resolve_right df)).resolve_right km
  rw [hz,Int.cast_zero] at hk
  exact (mul_eq_zero.mp hk).resolve_right (by unfold tick;positivity)

theorem coefficients (w : ℝ) (hw : w ≠ 0) (r d : ℕ) (hd : 0 < d) :
    Irrational (w*Real.sqrt 2*d^2) ∨ Irrational (d*w+2*r*d*w*Real.sqrt 2) := by
  by_cases h : Irrational (w*Real.sqrt 2)
  · left
    simpa only [Nat.cast_pow] using h.mul_natCast (show d^2 ≠ 0 by positivity)
  · right
    obtain ⟨a,ha⟩ := exists_rat_of_not_irrational h
    have iw : Irrational w := by
      by_contra he
      obtain ⟨b,hb⟩ := exists_rat_of_not_irrational he
      apply irrational_sqrt_two
      refine ⟨a/b,?_⟩
      rw [Rat.cast_div,← ha,← hb]
      field_simp
    have k := (iw.natCast_mul (show d ≠ 0 by omega)).add_ratCast (2*(r:ℚ)*d*a)
    push_cast at k
    rw [← ha] at k
    convert k using 1
    ring

theorem pell (p q n : ℕ) (h : (p:ℝ)^2-2*(q:ℝ)^2 = 1) (hp : 0 < p) :
    ((q:ℝ)*n+p*(n:ℝ)^2) - q*tick n = (n:ℝ)^2/(p+Real.sqrt 2*q) := by
  rw [eq_div_iff (by positivity : (p:ℝ)+Real.sqrt 2*q ≠ 0)]
  have a : ((p:ℝ)-Real.sqrt 2*q)*(p+Real.sqrt 2*q) = 1 := by
    rw [mul_comm,← sq_sub_sq,mul_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2),h]
  unfold tick
  calc
    _ = (n:ℝ)^2 * (((p:ℝ)-Real.sqrt 2*q)*(p+Real.sqrt 2*q)) := by ring
    _ = _ := by rw [a,mul_one]

theorem hundred (n : ℕ) (hn : n ≤ 100) :
    ∃ k : ℤ, 0 ≤ (k:ℝ)-18457556052*tick n ∧
      (k:ℝ)-18457556052*tick n < 1/1000000 := by
  refine ⟨((18457556052:ℤ)*n+26102926097*(n:ℤ)^2),?_⟩
  have a := pell 26102926097 18457556052 n (by norm_num) (by decide)
  push_cast at a ⊢
  rw [a]
  constructor
  · positivity
  · rw [div_lt_iff₀ (by positivity)]
    have e : (n:ℝ)^2 ≤ 10000 := by exact_mod_cast (show n^2 ≤ 10000 by nlinarith)
    linarith [Real.sqrt_nonneg 2]

#print axioms two_ticks
#print axioms coefficients
#print axioms pell
#print axioms hundred
end Sampling
