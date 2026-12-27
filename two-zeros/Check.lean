import Experiment

/-! A separate caller, including the original golden-ratio specialization
and an easy to play rescaled illustration. -/
open Origin Origin.Lift Origin.Experiment Monolithic102 Function
noncomputable section
namespace Visitor

theorem golden_collision :
    step gain (gain*1) 0 = phi^46 ∧ step gain (gain*1) gain = phi^46 ∧
    used 0 ≠ used gain := by
  have hn : gain ≠ 0 := (lt_trans zero_lt_one gain_gt_one).ne'
  have h : step gain (gain*1) 0 = phi^46 := by simpa using when_zero 1
  refine ⟨h,?_,by simp [used,hn]⟩
  rw [← h]
  simp [apply_step,start,hn]

theorem more_history_is_useless :
    tail gain gain 0 = tail gain gain gain ∧
    ¬ ∃ d : (ℕ → ℝ) → Bool, ∀ x, d (tail gain gain x) = used x := by
  have hp : gain ≠ 0 := (lt_trans zero_lt_one gain_gt_one).ne'
  exact ⟨identical hp hp,tail_no_reader hp hp⟩

theorem both_flags :
    (∀ n : ℕ, used (tail gain gain 0 n) = false) ∧
    (∀ n : ℕ, ((advance gain gain)^[n+1] (0,false)).2 = true) := by
  have hp : gain ≠ 0 := (lt_trans zero_lt_one gain_gt_one).ne'
  have hn : NoReturn gain := fun _ => (one_lt_pow₀ gain_gt_one (Nat.succ_ne_zero _)).ne'
  refine ⟨fun n => last_flag_fails hp hp n 0,fun n => ?_⟩
  rw [sharp_trajectory hp hp hn]
  simp [used]

theorem seed2 (x : ℝ) (n : ℕ) :
    tail gain (gain*1) x n ≠ tail gain (gain*2) x n ↔ x = 0 :=
  intervene_from_same_start (lt_trans zero_lt_one gain_gt_one).ne'
    one_ne_zero (by norm_num) (by norm_num) x n

theorem delayed (x : ℝ) :
    step gain (gain*1) (step gain gain x) = step gain (gain*2) (step gain gain x) := by
  have hp : gain ≠ 0 := (lt_trans zero_lt_one gain_gt_one).ne'
  exact later_seed_invisible hp hp _ _ x 0

theorem two_sided :
    advance 2 6 (0,false) = (12,true) ∧ advance 2 6 (6,false) = (12,false) ∧
    retreat 2 6 (12,true) = (0,false) ∧ retreat 2 6 (12,false) = (6,false) ∧
    step 2 10 0 = 20 ∧ step 2 10 6 = 12 := by
  have h : advance 2 6 (0,false) = (12,true) := by norm_num [first, start, used]
  have k : advance 2 6 (6,false) = (12,false) := by norm_num [first, start, used]
  refine ⟨h,k,?_,?_,?_,?_⟩
  · rw [← h,back_front _ _ (by norm_num)]
  · rw [← k,back_front _ _ (by norm_num)]
  · norm_num [apply_step,start]
  · norm_num [apply_step,start]

theorem phase_periodic {B : Type} [Finite B] (b : B)
    (U : ME073.ReversibleEvolution (ℝ × B)) :
    ¬ ∀ n : ℕ, (U.forward^[n] (0,b)).1 = (step 1 1)^[n] 0 :=
  fun h => finite_implies_no_return b one_ne_zero one_ne_zero U h 0 (by norm_num)

theorem display_threshold (n : ℕ) (e : ℝ) (he : 0 ≤ e) :
    (∃ d : ℝ → Bool → ℝ, ∀ x, d (tail 2 6 x n) (quiet e x) = x) ↔ e < 6 := by
  simpa using cutoff (q := 6) (a := 2) (by norm_num) (by norm_num) he n

theorem test_noisy_input {B : Type} [Finite B] (tag : ℝ → B) :
    ¬ ∃ d : ℝ → B → ℝ, ∀ x, d (band 2 6 (1/1000) x) (tag x) = x :=
  band_needs_infinite 2 6 (by norm_num) tag

theorem joint :
    ∃ (U : ME073.ReversibleEvolution State) (T : State → State),
      Involutive T ∧ ME074.conjugatesToReverse T T U.forward U.backward ∧
      (∀ x n, (U.forward^[n] (x,false)).1 = (step gain (gain * 1))^[n] x) ∧
      (∀ x (n : ℕ), (U.forward^[n+1] (x,false)).2 = used x) :=
  lift_for_seed 1 one_ne_zero

#print axioms golden_collision
#print axioms more_history_is_useless
#print axioms both_flags
#print axioms seed2
#print axioms delayed
#print axioms two_sided
#print axioms phase_periodic
#print axioms display_threshold
#print axioms test_noisy_input
#print axioms joint
end Visitor
