import FilterTail

/-!
Uniform continuity away from the origin for a varying family.
It also gives the error from taking the floor in the release grid.
-/
open Filter YM.PhysicalTime YM.Wilson YM.Blocking
open scoped Topology InnerProductSpace
noncomputable section
namespace ShortTime
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {S : ℝ → H →L[ℂ] H}

theorem Law.lag (p : Law S) (v : H) {d t : ℝ} (hd : 0 ≤ d) (n : ℕ)
    (enough : (n:ℝ)*d ≤ t) :
    (n:ℝ) * ‖S t v - S (t+d) v‖^2 ≤ ‖v‖^2 := by
  have nn : 0 ≤ (n:ℝ)*d := by positivity
  have h := (p.firm hd).budget n v
  rw [semigroup_block_power p.flow hd] at h
  have l := p.con (t - n*d) (sub_nonneg.mpr enough) (S (n*d) (v-S d v))
  rw [← p.flow.add_apply _ (sub_nonneg.mpr enough) _ nn, sub_add_cancel, map_sub,
    ← p.flow.add_apply _ (nn.trans enough) _ hd] at l
  apply le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) l 2)
    (Nat.cast_nonneg (α:=ℝ) n))
  exact le_trans (le_add_of_nonneg_right (sq_nonneg _)) h

theorem Law.unit (p : Law S) (v : H) (k : ℕ) :
    ((S 1)^k) v = S k v := by
  rw [semigroup_block_power p.flow (by norm_num : (0:ℝ) ≤ 1),mul_one]

variable {V : ℕ → Type*} [∀ i, NormedAddCommGroup (V i)]
    [∀ i, InnerProductSpace ℂ (V i)] (U : ∀ i, ℝ → V i →L[ℂ] V i)
    (law : ∀ i, Law (U i)) (z : ∀ i, V i)

include law
theorem lag_limit {b : ℝ} (bounded : Tendsto (fun i => ‖z i‖^2) atTop (𝓝 b))
    {d t : ℕ → ℝ} (hd : ∀ i, 0 ≤ d i) (dz : Tendsto d atTop (𝓝 0))
    {s : ℝ} (hs : 0 < s) (ts : Tendsto t atTop (𝓝 s)) :
    Tendsto (fun i => ‖U i (t i) (z i) - U i (t i + d i) (z i)‖) atTop (𝓝 0) := by
  apply tendsto_order.mpr
  refine ⟨fun _ h => Eventually.of_forall (fun _ => lt_of_lt_of_le h (norm_nonneg _)),?_⟩
  intro ε he
  obtain ⟨n,hn⟩ := exists_nat_gt ((b+1)/ε^2)
  have p := (div_lt_iff₀ (by positivity : 0 < ε^2)).mp hn
  have tiny : Tendsto (fun i => (n:ℝ)*d i) atTop (𝓝 0) := by
    simpa using dz.const_mul (n:ℝ)
  filter_upwards [bounded.eventually (gt_mem_nhds (show b < b+1 by linarith)),
    tiny.eventually (gt_mem_nhds (half_pos hs)),
    ts.eventually (lt_mem_nhds (show s/2 < s by linarith))] with i bound x y
  have h := (law i).lag (z i) (hd i) n (x.trans y).le
  by_contra! u
  have bad := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ he.le u 2)
    (Nat.cast_nonneg (α:=ℝ) n)
  exact (lt_irrefl _ ((h.trans_lt bound).trans_le (p.le.trans bad)))

theorem exact_moments (a : ℕ → ℝ) (ha : ∀ i, 0 < a i) (az : Tendsto a atTop (𝓝 0))
    (F : ℕ → ℝ)
    (obs : ∀ k, Tendsto (gridPair (fun i => U i (a i)) a z k) atTop (𝓝 (F k))) (k : ℕ) :
    Tendsto (fun i => (inner ℂ (z i) (((U i 1)^k) (z i))).re) atTop (𝓝 (F k)) := by
  have bound : Tendsto (fun i => ‖z i‖^2) atTop (𝓝 (F 0)) := by
    apply (obs 0).congr
    intro i
    simp [gridPair,gridIndex,inner_self_eq_norm_sq_to_K,pow_two]
  rcases k with _ | k
  · simpa [inner_self_eq_norm_sq_to_K,pow_two] using bound
  let N := k+1
  let t := fun i => (gridIndex (a i) N:ℝ)*a i
  let d := fun i => (N:ℝ)-t i
  have hd (i : ℕ) : 0 ≤ d i := by
    apply sub_nonneg.mpr
    exact (le_div_iff₀ (ha i)).mp (Nat.floor_le (div_nonneg (by positivity) (ha i).le))
  have ts : Tendsto t atTop (𝓝 (N:ℝ)) := grid_time_limit ha az N
  have dz : Tendsto d atTop (𝓝 0) := by
    simpa [d] using ts.const_sub (N:ℝ)
  have zero := lag_limit U law z bound hd dz (by unfold N;positivity) ts
  have norms : Tendsto (fun i => ‖z i‖) atTop (𝓝 (Real.sqrt (F 0))) := by
    simpa only [Real.sqrt_sq (norm_nonneg _)] using bound.sqrt
  have err : Tendsto (fun i => gridPair (fun i => U i (a i)) a z N i -
      (inner ℂ (z i) (((U i 1)^N) (z i))).re) atTop (𝓝 0) := by
    apply squeeze_zero_norm _ (show Tendsto (fun i => ‖z i‖*
        ‖U i (t i) (z i) - U i (t i + d i) (z i)‖) atTop (𝓝 0) from
        by simpa using norms.mul zero)
    intro i
    unfold gridPair
    rw [semigroup_block_power (law i).flow (ha i).le,(law i).unit,
        show t i + d i = (N:ℝ) by unfold d; ring,← Complex.sub_re,← inner_sub_right]
    exact (Complex.abs_re_le_norm _).trans (norm_inner_le_norm _ _)
  simpa only [sub_sub_cancel,sub_zero] using (obs N).sub err

#print axioms Law.lag
#print axioms Law.unit
#print axioms lag_limit
#print axioms exact_moments
end ShortTime

