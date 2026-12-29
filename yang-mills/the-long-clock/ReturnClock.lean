import CostScale
/-!
Two arms of a stationary Wilson path. The discrete estimates here use
the contraction and square root of the actual positive transfer.
No bound on an unheated comparison norm is needed in the passage.
-/
open YM.PhysicalTime YM.Wilson YM.Blocking TurnBack Refresh Real Filter
open scoped Topology InnerProductSpace
noncomputable section
namespace LongClock

def k (a : ℝ) := ⌈1/a⌉₊
def loss (c : ℕ → ℝ) (n : ℕ) := c n - c (n+1)

structure Returns (c : ℕ → ℝ) : Prop where
  pos : ∀ n, 0 ≤ c n
  mono : Antitone c
  convex : Antitone (loss c)

variable {c : ℕ → ℝ}

theorem run (h : Returns c) (n m : ℕ) :
    c n - c (n+m) ≤ m * loss c n := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.cast_succ,Nat.add_succ]
    have b := h.convex (Nat.le_add_right n m)
    unfold loss at *
    linarith only [b,ih]

theorem tail (h : Returns c) (n m : ℕ) :
    ((m:ℝ)+1)*loss c (n+m) ≤ c n - c (n+m+1) := by
  induction m with
  | zero => simp [loss]
  | succ m ih =>
    rw [Nat.cast_succ,Nat.add_succ]
    have close := mul_le_mul_of_nonneg_left (h.convex (Nat.le_succ (n+m)))
      (by positivity : 0 ≤ (m:ℝ)+1)
    unfold loss at *
    linarith only [close,ih]

theorem coarse {a : ℝ} (ha : 0 < a) {n : ℕ} (hn : 2 ≤ n) :
    ⌈(n:ℝ)/a⌉₊ ≤ n * k a ∧ n * k a < ⌈(n:ℝ)/a⌉₊ + n := by
  have h := (div_le_iff₀ ha).mp (Nat.le_ceil (1/a))
  have u := Nat.ceil_lt_add_one (div_nonneg zero_le_one ha.le)
  have l := Nat.le_ceil ((n:ℝ)/a)
  unfold k
  constructor
  · apply Nat.ceil_le.mpr
    rw [Nat.cast_mul,div_le_iff₀ ha]
    linarith only [mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α:=ℝ) n)]
  · have p : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
    have r := mul_lt_mul_of_pos_left u p
    rw [mul_add,← mul_div_assoc,mul_one] at r
    exact_mod_cast r.trans_le (add_le_add_left l (n:ℝ))

theorem one_tick (h : Returns c) {a : ℝ} (ha : 0 < a) {j : ℕ}
    (hj : ⌈2/a⌉₊ ≤ j) : loss c j ≤ a*c (k a) := by
  have r := h.convex hj
  apply r.trans
  obtain ⟨l,_,span⟩ := TurnBack.rounding ha
  have t := tail h (k a) (⌈2/a⌉₊ - k a)
  change k a ≤ ⌈2/a⌉₊ at l
  rw [Nat.add_sub_of_le l] at t
  have small : 1 ≤ a * (((⌈2/a⌉₊ - k a : ℕ):ℝ)+1) := by unfold k;linarith
  have p : 0 ≤ loss c ⌈2/a⌉₊ := sub_nonneg.mpr (h.mono (Nat.le_succ _))
  linarith only [mul_le_mul_of_nonneg_right small p, mul_le_mul_of_nonneg_left
    (t.trans (sub_le_self _ (h.pos _))) ha.le]

theorem round_error (h : Returns c) {a : ℝ} (ha : 0 < a) (n : ℕ) (hn : 2 ≤ n) :
    0 ≤ c ⌈(n:ℝ)/a⌉₊ - c (n*k a) ∧
      c ⌈(n:ℝ)/a⌉₊ - c (n*k a) ≤ n * (a*c (k a)) := by
  obtain ⟨lo,hi⟩ := coarse ha hn
  have p := one_tick h ha (Nat.ceil_mono (div_le_div_of_nonneg_right
    (show (2:ℝ) ≤ n by exact_mod_cast hn) ha.le))
  refine ⟨sub_nonneg.mpr (h.mono lo),?_⟩
  exact (sub_le_sub_left (h.mono hi.le) _).trans
    ((run h _ n).trans (mul_le_mul_of_nonneg_left p (Nat.cast_nonneg _)))

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (T : H →L[ℂ] H) (v : H) {a : ℝ} (ha : 0 < a)
    (phys : ∃ ω : H, ∃ D : H →ₗ.[ℂ] H, VacuumHamiltonian T a ω D)

include ha phys
theorem returns : Returns (returnAt T v) := by
  obtain ⟨_,D,sa,nn,_,_,step,_⟩ := phys
  let R := heatFlow D sa nn (a/2)
  have law := ShortTime.heat_law D sa nn
  have hh : 0 ≤ a/2 := by positivity
  have sq : R^2 = T := by
    ext z : 1
    unfold R
    rw [pow_two,mul_apply_eq_comp,← law.flow.add_apply _ hh _ hh,add_halves,step]
  have sym : ∀ x y, inner ℂ (R x) y = inner ℂ x (R y) := law.sym _ hh
  have val := moments T v R sym sq
  constructor
  · intro n
    rw [val]
    exact sq_nonneg _
  · apply antitone_nat_of_succ_le
    intro n
    rw [val,val,pow_succ' R n,mul_apply_eq_comp]
    exact pow_le_pow_left₀ (norm_nonneg _) (law.con _ hh _) 2
  · apply antitone_nat_of_succ_le
    intro n
    have w := sq_nonneg ‖(R^n) v - (R^(n+2)) v‖
    have id : (inner ℂ ((R^n) v) ((R^(n+2)) v)).re = ‖(R^(n+1)) v‖^2 := by
      rw [pow_succ' R (n+1),mul_apply_eq_comp,← sym,← mul_apply_eq_comp,← pow_succ',
          norm_sq_eq_re_inner (𝕜:=ℂ)]
      rfl
    rw [norm_sub_sq (𝕜:=ℂ)] at w
    change 0 ≤ ‖(R^n) v‖^2 - 2*(inner ℂ ((R^n) v) ((R^(n+2)) v)).re
      + ‖(R^(n+2)) v‖^2 at w
    rw [id] at w
    simp only [loss,val]
    change ‖(R^(n+1)) v‖^2 - ‖(R^(n+2)) v‖^2 ≤ _
    linarith only [w]

theorem late_loss :
    ‖hot T a v‖^2 - ret T a v ≤ a * returnAt T v (k a) := by
  have p := one_tick (returns T v ha phys) ha (TurnBack.rounding ha).2.1
  have s := ProbeBridge.symm_norm T _ _ ha phys.choose_spec.choose_spec
  rw [loss,twice _ _ s.1,PairedRate.odd_return _ _ s.1] at p
  exact p

#print axioms run
#print axioms tail
#print axioms coarse
#print axioms one_tick
#print axioms round_error
#print axioms returns
#print axioms late_loss
end LongClock

