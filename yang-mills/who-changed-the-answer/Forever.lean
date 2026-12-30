import Twin
noncomputable section
namespace EchoBox

def allowance (n t : ℕ) := 4 * relative n t

theorem geometric (n : ℕ) :
    ((n:ℝ)+1)^2 * (4/5:ℝ)^n ≤ 32 := by
  let a : ℕ → ℝ := fun k => (k:ℝ)^2 + 7*k + 32
  have bound (k : ℕ) : a k * (4/5:ℝ)^k ≤ 32 := by
    induction k with
    | zero => norm_num [a]
    | succ k ih =>
      have step : a (k+1)*(4/5) ≤ a k := by
        unfold a
        push_cast
        cases k with
        | zero => norm_num
        | succ k => push_cast; nlinarith [Nat.cast_nonneg (α:=ℝ) k]
      rw [pow_succ', ← mul_assoc]
      exact (mul_le_mul_of_nonneg_right step (by positivity)).trans ih
  have d : ((n:ℝ)+1)^2 ≤ a n := by unfold a;linarith [Nat.cast_nonneg (α:=ℝ) n]
  exact (mul_le_mul_of_nonneg_right d (by positivity)).trans (bound n)

theorem long_lived (n : ℕ) :
    0 < 1-rate n ∧ 1-rate n ≤ 16/((n:ℝ)+1)^2 := by
  have h := energy_strict n
  unfold rate
  constructor
  · linarith only [h.2]
  have b : (4/5:ℝ)^n ≤ 32/((n:ℝ)+1)^2 := by
    rw [le_div_iff₀ (by positivity),mul_comm]
    exact geometric n
  rw [show (32:ℝ)/((n:ℝ)+1)^2 = 2*(16/((n:ℝ)+1)^2) by ring] at b
  linarith only [b,h.1]

theorem plenty {n : ℕ} (hn : 7 ≤ n) : 1/2 ≤ energy n := by
  have k : (7:ℝ) ≤ n := by exact_mod_cast hn
  have h : (64:ℝ) ≤ ((n:ℝ)+1)^2 := by nlinarith
  have e := mul_le_mul_of_nonneg_right h (show 0 ≤ (4/5:ℝ)^n by positivity)
  linarith only [e,geometric n,(energy_strict n).1]

theorem all_delays {n : ℕ} (hn : 7 ≤ n) (t : ℕ) :
    allowance n t ≤ 4096 / ((n:ℝ)+1) := by
  have pos := energy_live (n:=n) (by omega)
  rw [allowance,same_delay (by omega),← mul_div_assoc,div_le_div_iff₀ pos (by positivity)]
  have e := mul_le_mul_of_nonneg_right (budget_upper n) (show 0 ≤ (n:ℝ)+1 by positivity)
  have q : (n:ℝ)*(n+1) ≤ ((n:ℝ)+1)^2 := by nlinarith
  have m := mul_le_mul_of_nonneg_right q (show 0 ≤ (4/5:ℝ)^n by positivity)
  linarith only [e,m,geometric n,plenty hn]

theorem forever (ε : ℝ) (he : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, 1-ε < rate n ∧ rate n < 1 ∧ ∀ t, allowance n t < ε := by
  obtain ⟨k,hk⟩ := exists_nat_gt (4096/ε)
  refine ⟨max 7 k,fun n hn => ?_⟩
  have ne : (k:ℝ) ≤ n := by exact_mod_cast (le_trans (le_max_right 7 k) hn)
  have b : 4096 / ((n:ℝ)+1) < ε := by
    rw [div_lt_iff₀ (by positivity)]
    have e := (div_lt_iff₀ he).mp (hk.trans_le ne)
    linarith
  have c : 16 / ((n:ℝ)+1)^2 ≤ 4096 / ((n:ℝ)+1) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [Nat.cast_nonneg (α:=ℝ) n]
  have r := long_lived n
  exact ⟨by linarith only [b,c,r.2],by linarith only [r.1],
    fun t => (all_delays (le_trans (le_max_left 7 k) hn) t).trans_lt b⟩

#print axioms geometric
#print axioms long_lived
#print axioms plenty
#print axioms all_delays
#print axioms forever
end EchoBox
end
