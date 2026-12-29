import LiveWinner
/-!
The last two observation windows for the finite roster determine a
positive threshold. Its limit is the sharp whole-sector threshold.
-/
open LastSignal Filter YM.OperatorForm YM.PhysicalTime YM.Mosco
open Real (exp log exp_pos)
open scoped Topology InnerProductSpace
noncomputable section
namespace BothTurns

variable {f : ℕ → ℕ → ℝ}
    (h : ∀ j, Shape (f j)) (pos : ∀ j n, 0 < f j n)
    (fall : ∀ j n, f j (n+1) < f j n)

def worst (f : ℕ → ℕ → ℝ) (N : ℕ) :=
  (Finset.range (N+1)).sup' ⟨0,Finset.mem_range.mpr (by omega)⟩ (fun j => ratio f j (N+1))
def rate (f : ℕ → ℕ → ℝ) (N : ℕ) := -log (worst f N)/2

include h pos in
theorem later (j : ℕ) : Monotone (ratio f j) := by
  apply monotone_nat_of_le_succ
  intro n
  rw [ratio,ratio,div_le_div_iff₀ (pos j n) (pos j (n+1)),← sq,mul_comm _ (f j n)]
  exact (h j).square n

theorem roster {N j : ℕ} (hj : j ≤ N) : ratio f j (N+1) ≤ worst f N :=
  Finset.le_sup' (f:=fun i => ratio f i (N+1)) (Finset.mem_range.mpr (by omega : j < N+1))

include h pos in
theorem covers {N j n : ℕ} (hj : j ≤ N) (hn : n ≤ N) :
    ratio f j (n+1) ≤ worst f N :=
  (later h pos j (Nat.succ_le_succ hn)).trans (roster hj)

include pos in
theorem above (N : ℕ) : 0 < worst f N :=
  (div_pos (pos 0 _) (pos 0 _)).trans_le (roster (Nat.zero_le N))

include pos fall in
theorem under (N : ℕ) : worst f N < 1 := by
  obtain ⟨j,_,eq⟩ := Finset.exists_mem_eq_sup' (s:=Finset.range (N+1))
    ⟨0,Finset.mem_range.mpr (by omega)⟩ (fun j => ratio f j (N+1))
  exact lt_of_eq_of_lt eq ((div_lt_one (pos j (N+1))).mpr (fall j _))

include pos fall in
theorem positive_rate (N : ℕ) : 0 < rate f N :=
  div_pos (neg_pos.mpr (Real.log_neg (above pos N) (under pos fall N))) (by norm_num)

include pos in
theorem calibrate (N : ℕ) : q (rate f N) = worst f N := by
  rw [q,sq,← Real.exp_add,rate,show -(-log (worst f N)/2) + -(-log (worst f N)/2) =
    log (worst f N) by ring,Real.exp_log (above pos N)]

include h pos in
theorem limit : Tendsto (worst f) atTop (𝓝 (edge f)) := by
  apply tendsto_order.mpr
  constructor
  · intro b hb
    have ex : ∃ j n, b < ratio f j n := by
      by_contra! no
      exact hb.not_ge (ciSup_le (fun p : ℕ × ℕ => no p.1 p.2))
    obtain ⟨j,n,gt⟩ := ex
    filter_upwards [eventually_ge_atTop j,eventually_ge_atTop n] with N hj hn
    exact gt.trans_le (((later h pos j) (le_trans hn (Nat.le_succ _))).trans (roster hj))
  intro b hb
  refine Eventually.of_forall fun N => lt_of_le_of_lt ?_ hb
  exact Finset.sup'_le _ _ fun j _ => below h j _

include h pos in
theorem rate_limit : Tendsto (rate f) atTop (𝓝 (-log (edge f)/2)) := by
  have p : 0 < edge f := (div_pos (pos 0 1) (pos 0 0)).trans_le (below h 0 0)
  exact ((limit h pos).log p.ne').neg.div_const _

#print axioms later
#print axioms roster
#print axioms covers
#print axioms above
#print axioms under
#print axioms positive_rate
#print axioms calibrate
#print axioms limit
#print axioms rate_limit
end BothTurns
