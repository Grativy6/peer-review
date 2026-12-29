import BothWays

/-!
A single test vector heated to one physical unit per lattice and word.
The exponent comes from the two-route estimate, with the exact loss
from rounding upward at times one and two.
-/
open Real Set Filter YM.Wilson YM.PhysicalTime YM.Blocking
open scoped Topology InnerProductSpace
noncomputable section
namespace PairedRate

theorem price {B a m : ℝ} (hb : 0 ≤ B) (pay : m*a*(1+B) ≤ 1) :
    B/(1+B) ≤ exp (-m*a) := by
  apply le_trans _ (Real.add_one_le_exp _)
  apply (div_le_iff₀ (by positivity : 0 < 1+B)).mpr
  linarith only [pay]

theorem exact_price {B a m : ℝ} (hb : 0 ≤ B) :
    B/(1+B) ≤ exp (-m*a) ↔ (exp (m*a)-1)*B ≤ 1 := by
  rw [neg_mul,exp_neg,← one_div,div_le_div_iff₀ (by positivity) (exp_pos _)]
  constructor <;> intro h <;> linarith

theorem half_chain (c : ℕ → ℝ) (nn : ∀ j, 0 ≤ c j)
    (lc : ∀ j, c (j+1)^2 ≤ c j*c (j+2))
    {q : ℝ} (pos : 0 < q) {n : ℕ} (last : c (n+1) ≤ q*c n) :
    ∀ j ≤ n, c (j+1) ≤ q*c j := by
  intro j hj
  obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le hj
  clear hj
  induction d generalizing j with
  | zero => simpa [hd] using last
  | succ d ih =>
    have l := ih (j+1) (by omega)
    by_cases zero : c (j+1) = 0
    · rw [zero]
      exact mul_nonneg pos.le (nn _)
    apply le_of_mul_le_mul_left _ (lt_of_le_of_ne (nn (j+1)) (Ne.symm zero))
    linarith only [lc j,mul_le_mul_of_nonneg_left l (nn j)]

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (T : H →L[ℂ] H) (z : H)

theorem odd_return (sym : ∀ x y, inner ℂ (T x) y = inner ℂ x (T y)) (k : ℕ) :
    TurnBack.returnAt T z (2*k+1) = (inner ℂ ((T^k) z) (T ((T^k) z))).re := by
  unfold TurnBack.returnAt
  rw [two_mul,Nat.add_assoc,pow_add,pow_succ' T k,mul_apply_eq_comp,
    mul_apply_eq_comp,← ShortTime.symmetric_power _ sym]

def Fits (a β C : ℝ) : Prop :=
  let u := (T ^ ⌈1/a⌉₊) z
  ∃ A V D E, BothWays.Scores (‖u‖^2) (inner ℂ u (T u)).re (‖T u‖^2) β C A V D E

variable [CompleteSpace H]
theorem late_cap {a m : ℝ} (ha : 0 < a) (hm : 0 < m)
    (phys : ∃ ω : H, ∃ D : H →ₗ.[ℂ] H, VacuumHamiltonian T a ω D)
    (cap : let v := (T ^ ⌈1/a⌉₊) z
           (inner ℂ v (T v)).re ≤ exp (-m*a) * ‖v‖^2) :
    TurnBack.returnAt T z ⌈2/a⌉₊ ≤ TurnBack.returnAt T z ⌈1/a⌉₊ * exp (-m*(1-a)) := by
  obtain ⟨ω,Ham,sa,nn,_,_,eq,_⟩ := phys
  have law := ShortTime.heat_law Ham sa nn
  have sym : ∀ x y, inner ℂ (T x) y = inner ℂ x (T y) := by
    rw [← eq]
    exact law.sym _ ha.le
  let R := heatFlow Ham sa nn (a/2)
  have h : 0 ≤ a/2 := by positivity
  have sq : R^2=T := by
    ext v : 1
    unfold R
    rw [pow_two,mul_apply_eq_comp,← law.flow.add_apply _ h _ h,add_halves,eq]
  have pos (j : ℕ) : 0 ≤ TurnBack.returnAt T z j := by
    rw [TurnBack.moments T z R (law.sym _ h) sq]
    exact sq_nonneg _
  let k := ⌈1/a⌉₊
  have c : TurnBack.returnAt T z (2*k+1) ≤ exp (-m*a) * TurnBack.returnAt T z (2*k) := by
    rw [odd_return _ _ sym,TurnBack.twice _ _ sym]
    exact cap
  have steps := half_chain _ pos (TurnBack.convex T z R (law.sym _ h) sq) (exp_pos _) c
  obtain ⟨up,down,span⟩ := TurnBack.rounding ha
  have ret := TurnBack.consecutive _ _ (exp_pos _) steps _ _ up (Nat.le_succ_of_le down)
  apply ret.trans
  apply mul_le_mul_of_nonneg_left _ (pos _)
  rw [← Real.exp_nat_mul,Real.exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_left span hm.le]

theorem late {a β C m : ℝ} (ha : 0 < a) (hm : 0 < m)
    (phys : ∃ ω : H, ∃ D : H →ₗ.[ℂ] H, VacuumHamiltonian T a ω D)
    (test : Fits T z a β C) (size : m*a*(1+β*C) ≤ 1) :
    TurnBack.returnAt T z ⌈2/a⌉₊ ≤ TurnBack.returnAt T z ⌈1/a⌉₊ * exp (-m*(1-a)) := by
  apply late_cap T z ha hm phys
  obtain ⟨A,V,D,E,ok⟩ := test
  exact (BothWays.sharp ok).trans (mul_le_mul_of_nonneg_right
      (price (mul_nonneg ok.coupling.le ok.static) size) (sq_nonneg _))

variable {V : ℕ → Type*} [∀ i, NormedAddCommGroup (V i)] [∀ i, InnerProductSpace ℂ (V i)]
    [∀ i, CompleteSpace (V i)] (U : ∀ i, V i →L[ℂ] V i) (a : ℕ → ℝ)
    (ha : ∀ i, 0 < a i) (az : Tendsto a atTop (𝓝 0))
    (phys : ∀ i, ∃ ω : V i, ∃ H : V i →ₗ.[ℂ] V i, VacuumHamiltonian (U i) (a i) ω H)
    (v : ∀ i, V i)
include ha az phys in
theorem passage {b c m : ℝ} (hm : 0 < m)
    (one : Tendsto (Later.read U a v 1) atTop (𝓝 b))
    (two : Tendsto (Later.read U a v 2) atTop (𝓝 c))
    (β : ℕ → ℝ) (test : ∃ᶠ i in atTop, ∃ C : ℝ,
      Fits (U i) (v i) (a i) (β i) C ∧ m*a i*(1+β i*C) ≤ 1) :
    c ≤ b * exp (-m) := by
  have p : Tendsto (fun i => exp (-m*(1-a i))) atTop (𝓝 (exp (-m))) := by
    simpa using ((az.const_sub 1).const_mul (-m)).rexp
  apply le_of_tendsto_of_tendsto_of_frequently two (one.mul p)
  apply test.mono
  rintro i ⟨C,t,h⟩
  exact late (U i) (v i) (ha i) hm (phys i) t h

include ha az phys in
theorem overspend {b c m : ℝ} (hm : 0 < m)
    (one : Tendsto (Later.read U a v 1) atTop (𝓝 b))
    (two : Tendsto (Later.read U a v 2) atTop (𝓝 c))
    (β : ℕ → ℝ) (obstruction : b * exp (-m) < c) :
    ∀ᶠ i in atTop, ∀ C : ℝ, Fits (U i) (v i) (a i) (β i) C → 1 < m*a i*(1+β i*C) := by
  by_contra! bad
  exact (not_le_of_gt obstruction) (passage U a ha az phys v hm one two β bad)

#print axioms price
#print axioms exact_price
#print axioms half_chain
#print axioms odd_return
#print axioms late_cap
#print axioms late
#print axioms passage
#print axioms overspend
end PairedRate

