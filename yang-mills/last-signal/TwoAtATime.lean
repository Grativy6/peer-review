import Persistence
/-!
At step n+1 read only the retained label and the new challenger at
the current horizon. Keep one of them. The future reading of that
label is the test, not a selection input.
-/
open Filter
open scoped Topology
noncomputable section
namespace LastSignal

def Fair (ask : ℕ → ℕ) := ∀ i, ∃ᶠ n in atTop, ask n = i

def circuit (n : ℕ) := (Nat.unpair n).1

theorem returns : Fair circuit := by
  intro i
  apply frequently_atTop.mpr
  intro k
  exact ⟨Nat.pair i k,Nat.right_le_pair _ _,by simp [circuit,Nat.unpair_pair]⟩

structure Screen (f : ℕ → ℕ → ℝ) (ask keep : ℕ → ℕ) (K : ℝ) (e : ℕ → ℝ) : Prop where
  fair : Fair ask
  factor : 1 ≤ K
  errors : ∀ n, 0 ≤ e n
  old : ∀ n, f (keep n) (n+1) ≤ f (keep (n+1)) (n+1)+e (n+1)
  tryNew : ∀ n, f (ask n) (n+1) ≤ K*f (keep (n+1)) (n+1)+e (n+1)

def choose (ask : ℕ → ℕ) (s : ℕ → ℕ → ℝ) (K : ℝ) : ℕ → ℕ
  | 0 => 0
  | n+1 =>
    let i := choose ask s K n
    if K*s i (n+1) < s (ask n) (n+1) then ask n else i

theorem two_options (ask : ℕ → ℕ) (s : ℕ → ℕ → ℝ) (K : ℝ) (n : ℕ) :
    choose ask s K (n+1) = ask n ∨ choose ask s K (n+1) = choose ask s K n := by
  rw [choose]
  split <;> simp

/-- Accept the challenger only when its lower bound beats the
incumbent's upper bound. Relative width need not shrink. -/
theorem cautious {f s : ℕ → ℕ → ℝ} {K : ℝ} (k : 1 ≤ K)
    {ask : ℕ → ℕ} (fair : Fair ask) (shape : ∀ i, Shape (f i))
    (lower : ∀ i n, s i n ≤ f i n) (upper : ∀ i n, f i n ≤ K*s i n) :
    Screen f ask (choose ask s K) (K^2) (fun _ => 0) := by
  have kp := zero_le_one.trans k
  have k2 : 1 ≤ K^2 := one_le_pow₀ k
  refine ⟨fair,k2,fun _ => le_rfl,?_,?_⟩
  · intro n
    rw [choose.eq_2,add_zero]
    split
    · next h => exact (upper _ _).trans (h.le.trans (lower _ _))
    · exact le_rfl
  · intro n
    rw [choose.eq_2,add_zero]
    split
    · exact le_mul_of_one_le_left ((shape _).pos _) k2
    · next h =>
      apply (upper _ _).trans
      rw [sq,mul_assoc]
      exact mul_le_mul_of_nonneg_left ((le_of_not_gt h).trans
        (mul_le_mul_of_nonneg_left (lower _ _) kp)) kp

theorem exact_screen (f : ℕ → ℕ → ℝ) (shape : ∀ i, Shape (f i)) :
    Screen f circuit (choose circuit f 1) 1 (fun _ => 0) := by
  simpa only [one_pow] using cautious (f:=f) (s:=f) le_rfl returns shape
    (fun _ _ => le_rfl) (fun _ _ => (one_mul _).symm.le)

theorem approximate {f s : ℕ → ℕ → ℝ} {ask : ℕ → ℕ} (fair : Fair ask)
    (e : ℕ → ℝ) (nn : ∀ n, 0 ≤ e n)
    (accuracy : ∀ i n, |s i n - f i n| ≤ e n) :
    Screen f ask (choose ask s 1) 1 (fun n => 2*e n) := by
  have h (i j n) (le : s i n ≤ s j n) : f i n ≤ f j n+2*e n := by
    linarith only [le,(abs_le.mp (accuracy i n)).1,(abs_le.mp (accuracy j n)).2]
  refine ⟨fair,le_rfl,fun _ => mul_nonneg zero_le_two (nn _),?_,?_⟩
  · intro n
    apply h
    rw [choose.eq_2]
    rw [one_mul]
    split
    · next win => exact win.le
    · exact le_rfl
  · intro n
    rw [one_mul]
    apply h
    rw [choose.eq_2]
    rw [one_mul]
    split
    · exact le_rfl
    · next lose => exact le_of_not_gt lose

#print axioms returns
#print axioms two_options
#print axioms cautious
#print axioms exact_screen
#print axioms approximate
end LastSignal

