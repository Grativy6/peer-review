import TurnBack
/-!
The last step is charged only on the heated comparison vector.
The functions D and P are the two variance terms. Their analytic
identification with the Wilson pair is outside this file.
-/
open Filter Real Set YM.PhysicalTime YM.Wilson YM.Blocking
open scoped Topology InnerProductSpace
noncomputable section
namespace LateTest

structure Receipt (β C start finish : ℝ) (A D P E : ℝ → ℝ) : Prop where
  coupling : 0 < β
  constant : 0 ≤ C
  cont : ContinuousOn A (Icc 0 1)
  left : A 0 = start
  right : A 1 = finish
  nn : ∀ t ∈ Ioo (0:ℝ) 1, 0 ≤ A t
  split : ∀ t ∈ Ioo (0:ℝ) 1, A t = D t + P t
  dissipation : ∀ t ∈ Ioo (0:ℝ) 1, HasDerivAt A (-(E t/β)) t
  noise : ∀ t ∈ Ioo (0:ℝ) 1, D t ≤ t*(1-t)/β * E t
  pair : ∀ t ∈ Ioo (0:ℝ) 1, P t ≤ C*((1-t)^2+t^2)*E t

theorem budget {β C x y : ℝ} {A D P E : ℝ → ℝ} (r : Receipt β C x y A D P E) :
    Across.Budget (β*C) A := by
  refine ⟨mul_nonneg r.coupling.le r.constant,r.cont,
    fun t h => (r.dissipation t h).differentiableAt,r.nn,?_⟩
  intro t h
  rw [(r.dissipation t h).deriv,neg_neg]
  exact Across.combine r.coupling (r.split t h) (r.noise t h) (r.pair t h)

theorem one_step {β C x y : ℝ} {A D P E : ℝ → ℝ} (r : Receipt β C x y A D P E) :
    y ≤ x * exp (-Across.speed (β*C)) := by
  simpa only [r.left,r.right] using Across.decay (budget r)

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (T : H →L[ℂ] H) (z : H)

def Paid (a β C : ℝ) : Prop :=
  let u := (T ^ ⌈1/a⌉₊) z
  ∃ A D P E, Receipt β C (‖u‖^2) (‖T u‖^2) A D P E

variable [CompleteSpace H]

theorem late {a β C m : ℝ} (ha : 0 < a) (hm : 0 < m)
    (phys : ∃ ω : H, ∃ D : H →ₗ.[ℂ] H, VacuumHamiltonian T a ω D)
    (test : Paid T z a β C) (size : m*a*(1+4*(β*C)) ≤ 3) :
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
  obtain ⟨A,D,P,E,ok⟩ := test
  have c : TurnBack.returnAt T z (2*k+2) ≤ exp (-m*a)^2 * TurnBack.returnAt T z (2*k) := by
    rw [show 2*k+2 = 2*(k+1) by omega,TurnBack.twice _ _ sym,TurnBack.twice _ _ sym,
        pow_succ' T k,mul_apply_eq_comp,mul_comm (exp _ ^ 2)]
    exact (one_step ok).trans (mul_le_mul_of_nonneg_left
      (TurnBack.price (budget ok).nn size) (sq_nonneg _))
  have steps := TurnBack.backwards _ pos (TurnBack.convex T z R (law.sym _ h) sq)
    _ (exp_pos _) c
  obtain ⟨up,down,span⟩ := TurnBack.rounding ha
  have ret := TurnBack.consecutive _ _ (exp_pos _) steps _ _ up (Nat.le_succ_of_le down)
  apply ret.trans
  apply mul_le_mul_of_nonneg_left _ (pos _)
  rw [← Real.exp_nat_mul,Real.exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_left span hm.le]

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
      Paid (U i) (v i) (a i) (β i) C ∧ m*a i*(1+4*(β i*C)) ≤ 3) :
    c ≤ b * exp (-m) := by
  have p : Tendsto (fun i => exp (-m*(1-a i))) atTop (𝓝 (exp (-m))) := by
    simpa using ((az.const_sub 1).const_mul (-m)).rexp
  apply le_of_tendsto_of_tendsto_of_frequently two (one.mul p)
  apply test.mono
  rintro i ⟨C,t,h⟩
  exact late (U i) (v i) (ha i) hm (phys i) t h

#print axioms budget
#print axioms one_step
#print axioms late
#print axioms passage
end LateTest

