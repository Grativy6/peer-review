import Origin

/-! Proposed real-valued extension with one initially clear bit. This is
a constructed example testing the ME-073 and ME-074 interfaces, not a
claim that the source requires a connection to those equations. -/
noncomputable section
open Monolithic102 Function
namespace Origin.Lift

abbrev State := ℝ × Bool
def swap (q : ℝ) : Equiv.Perm State := Equiv.swap (0,false) (q,true)
def scale (a : ℝ) (z : State) : State := (a*z.1,z.2)
def advance (a q : ℝ) (z : State) := scale a (swap q z)
def retreat (a q : ℝ) (z : State) := swap q (scale a⁻¹ z)

theorem twice (q : ℝ) (z : State) : swap q (swap q z) = z :=
  Equiv.swap_apply_self _ _ _

theorem back_front (a q : ℝ) (ha : a ≠ 0) (z : State) :
    retreat a q (advance a q z) = z := by
  unfold retreat advance
  rw [show scale a⁻¹ (scale a (swap q z)) = swap q z by
    simp [scale,inv_mul_cancel_left₀ ha], twice]

theorem front_back (a q : ℝ) (ha : a ≠ 0) (z : State) :
    advance a q (retreat a q z) = z := by
  rw [advance, retreat, twice]
  simp [scale, mul_inv_cancel_left₀ ha]

def evolution (a q : ℝ) (ha : a ≠ 0) : ME073.ReversibleEvolution State :=
  ⟨advance a q, retreat a q, back_front a q ha, front_back a q ha⟩

/-- J inverts the scale around q and fixes zero by definition. -/
def mirror (q : ℝ) (z : State) : State := (q^2/z.1, z.2)
def reverse (q : ℝ) (z : State) := swap q (mirror q z)

theorem mirror_twice {q : ℝ} (hq : q ≠ 0) : Involutive (mirror q) := by
  rintro ⟨x,b⟩
  simp [mirror,div_div_eq_mul_div,mul_div_cancel_left₀ _ (pow_ne_zero 2 hq)]

theorem commute {q : ℝ} (hq : q ≠ 0) (z : State) :
    mirror q (swap q z) = swap q (mirror q z) := by
  have hz : mirror q (0,false) = (0,false) := by simp [mirror]
  have hq' : mirror q (q,true) = (q,true) := by
    simp [mirror,sq,mul_div_cancel_right₀ _ hq]
  unfold swap
  rw [(mirror_twice hq).injective.map_swap, hz, hq']

theorem reverse_twice {q : ℝ} (hq : q ≠ 0) : Involutive (reverse q) := by
  intro z
  unfold reverse
  rw [commute hq, twice, mirror_twice hq]

theorem mirror_scale (a q : ℝ) (z : State) :
    mirror q (scale a z) = scale a⁻¹ (mirror q z) := by
  rcases z with ⟨x,b⟩
  simp only [scale, mirror, Prod.mk.injEq, and_true, div_eq_mul_inv, mul_inv_rev]
  ring

theorem reverses {q : ℝ} (hq : q ≠ 0) (a : ℝ) :
    ME074.conjugatesToReverse (reverse q) (reverse q) (advance a q) (retreat a q) := by
  intro z
  unfold reverse advance retreat
  rw [twice, mirror_scale, mirror_twice hq]

theorem first (a q x : ℝ) : advance a q (x,false) = (a*start q x, used x) := by
  by_cases hx : x = 0
  · subst x; simp [advance, swap, scale, start, used]
  · have h : (x,false) ≠ ((0:ℝ),false) := by simp [hx]
    have j : (x,false) ≠ (q,true) := by simp
    rw [advance, swap, Equiv.swap_apply_of_ne_of_ne h j]
    simp [scale,start,used,hx]

/-- The value q must never return to q by a positive number of multiplications. -/
def NoReturn (a : ℝ) := ∀ n : ℕ, a^(n+1) ≠ 1

theorem sharp_trajectory {a q : ℝ} (ha : a ≠ 0) (hq : q ≠ 0) (hn : NoReturn a)
    (x : ℝ) (n : ℕ) :
    (advance a q)^[n+1] (x,false) = (tail a q x n,used x) := by
  unfold tail
  rw [all_steps ha hq]
  induction n with
  | zero => simp [first]
  | succ n ih =>
    rw [iterate_succ_apply', ih]
    have nz : a^(n+1)*start q x ≠ 0 := mul_ne_zero (pow_ne_zero _ ha) (start_ne hq x)
    have left : (a^(n+1)*start q x,used x) ≠ ((0:ℝ),false) :=
      fun e => nz (congrArg Prod.fst e)
    have right : (a^(n+1)*start q x,used x) ≠ (q,true) := by
      by_cases h : x = 0
      · subst x
        intro e
        have eq : a^(n+1)*q = q := by simpa [start] using congrArg Prod.fst e
        exact hn n (mul_right_cancel₀ hq (eq.trans (one_mul _).symm))
      · simp [used,h]
    rw [advance, swap, Equiv.swap_apply_of_ne_of_ne left right]
    simp only [scale,Prod.mk.injEq,and_true]
    rw [pow_succ]
    ring

theorem projects {a q : ℝ} (ha : a ≠ 0) (hq : q ≠ 0) (hn : NoReturn a)
    (x : ℝ) (n : ℕ) :
    ((advance a q)^[n] (x,false)).1 = (step a q)^[n] x := by
  cases n with
  | zero => rfl
  | succ n => rw [sharp_trajectory ha hq hn]; rfl

/-- No singleton memory suffices, even without requiring ME-074. -/
theorem need_bit {B : Type} [Subsingleton B] (b : B) {q : ℝ} (hq : q ≠ 0)
    (a : ℝ) (U : ME073.ReversibleEvolution (ℝ × B))
    (agrees : ∀ x, (U.forward (x,b)).1 = step a q x) : False := by
  have inj : Injective U.forward := LeftInverse.injective U.backward_forward
  have h : U.forward (0,b) = U.forward (q,b) := by
    apply Prod.ext
    · rw [agrees, agrees]; simp [apply_step,start,hq]
    · exact Subsingleton.elim _ _
  exact hq (congrArg Prod.fst (inj h).symm)

/-- No reversible projection can implement the collision on every hidden
    state as well as on fresh starts. Every image would miss zero. -/
theorem no_hidden_all {B : Type} (b : B) {a q : ℝ} (ha : a ≠ 0) (hq : q ≠ 0)
    (U : ME073.ReversibleEvolution (ℝ × B))
    (all : ∀ z, (U.forward z).1 = step a q z.1) : False := by
  have h := all (U.backward (0,b))
  rw [U.forward_backward, apply_step] at h
  exact mul_ne_zero ha (start_ne hq _) h.symm

theorem lift_for_seed (s : ℝ) (hs : s ≠ 0) :
    ∃ (U : ME073.ReversibleEvolution State) (T : State → State),
      Involutive T ∧ ME074.conjugatesToReverse T T U.forward U.backward ∧
      (∀ x n, ((U.forward)^[n] (x,false)).1 = (step gain (gain*s))^[n] x) ∧
      (∀ x (n : ℕ), ((U.forward)^[n+1] (x,false)).2 = used x) := by
  have ha : gain ≠ 0 := (lt_trans zero_lt_one gain_gt_one).ne'
  have hq := mul_ne_zero ha hs
  have hn : NoReturn gain := fun _ => (one_lt_pow₀ gain_gt_one (Nat.succ_ne_zero _)).ne'
  refine ⟨evolution gain (gain*s) ha,reverse (gain*s),reverse_twice hq,
    reverses hq gain, projects ha hq hn, ?_⟩
  intro x n
  exact congrArg Prod.snd (sharp_trajectory ha hq hn x n)

#print axioms mirror_twice
#print axioms reverse_twice
#print axioms reverses
#print axioms sharp_trajectory
#print axioms projects
#print axioms need_bit
#print axioms no_hidden_all
#print axioms lift_for_seed
end Origin.Lift
