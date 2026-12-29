import FilterMoments

/-!
No loss on a shrinking interval. The test spaces may change with i.
All matches concern a single observed vector at a time. They use no
cross-moment convergence, identification maps or rate estimates.
-/
open Filter YM.PhysicalTime YM.Wilson YM.Blocking YM.OperatorForm
open scoped Topology InnerProductSpace
noncomputable section
namespace ShortTime
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (S : ℝ → H →L[ℂ] H) (p : Law S) (inj : Function.Injective (S 1)) (v : H)
    {V : ℕ → Type*} [∀ i, NormedAddCommGroup (V i)] [∀ i, InnerProductSpace ℂ (V i)]
    (U : ∀ i, ℝ → V i →L[ℂ] V i) (law : ∀ i, Law (U i))
    (z : ∀ i, V i) (a : ℕ → ℝ) (ha : ∀ i, 0 < a i) (az : Tendsto a atTop (𝓝 0))

include p inj law ha az in
theorem shrinking
    (obs : ∀ k : ℕ, Tendsto (gridPair (fun i => U i (a i)) a z k) atTop
      (𝓝 (inner ℂ v (S k v)).re))
    (d : ℕ → ℝ) (hd : ∀ i, 0 ≤ d i) (dz : Tendsto d atTop (𝓝 0)) :
    Tendsto (fun i => ‖z i - U i (d i) (z i)‖) atTop (𝓝 0) := by
  have data (k : ℕ) : Tendsto (fun i => (inner ℂ (z i) (((U i 1)^k) (z i))).re)
      atTop (𝓝 ((inner ℂ v (((S 1)^k) v)).re)) := by
    rw [p.unit]
    exact exact_moments U law z a ha az _ obs k
  have b : Tendsto (fun i => ‖z i‖^2) atTop (𝓝 (‖v‖^2)) := by
    simpa [inner_self_eq_norm_sq_to_K,pow_two] using data 0
  have l := lag_limit U law z b hd dz zero_lt_one
    (tendsto_const_nhds (x:=(1:ℝ)) (f:=atTop))
  refine tendsto_order.mpr ⟨fun _ h => Eventually.of_forall
    (fun _ => lt_of_lt_of_le h (norm_nonneg _)),?_⟩
  intro ε he
  obtain ⟨n,hn⟩ := erase (S 1) (p.firm zero_le_one) (p.sym 1 zero_le_one) inj v he
  have m := norm_filter (S 1) v (fun i => U i 1) z (p.sym 1 zero_le_one)
    (fun i => (law i).sym 1 zero_le_one) data n
  have high := m.add (l.const_mul (n:ℝ))
  rw [mul_zero,add_zero] at high
  filter_upwards [high.eventually (gt_mem_nhds hn)] with i h
  exact ((law i).split _ n (hd i)).trans_lt h

theorem heat_law (D : H →ₗ.[ℂ] H) (sa : IsSelfAdjoint D)
    (nn : ∀ x : D.domain, 0 ≤ (inner ℂ x.val (D x)).re) :
    Law (heatFlow D sa nn) := by
  obtain ⟨law,gen⟩ := heat_laws D sa nn
  exact ⟨law,symmetric_of_generator law D sa gen,contractive_of_generator law D sa gen nn⟩

variable [∀ i, CompleteSpace (V i)] (T : ∀ i, V i →L[ℂ] V i)
    (phys : ∀ i, ∃ ω : V i, ∃ D : V i →ₗ.[ℂ] V i, VacuumHamiltonian (T i) (a i) ω D)

include p inj ha az phys in
theorem lattice
    (obs : ∀ k : ℕ, Tendsto (gridPair T a z k) atTop (𝓝 (inner ℂ v (S k v)).re))
    (q : ℕ → ℕ) (short : Tendsto (fun i => (q i:ℝ)*a i) atTop (𝓝 0)) :
    Tendsto (fun i => ‖z i - ((T i)^(q i)) (z i)‖) atTop (𝓝 0) := by
  have clocks (i : ℕ) : ∃ R : ℝ → V i →L[ℂ] V i, Law R ∧ R (a i) = T i := by
    obtain ⟨_,D,sa,nn,_,_,step,_⟩ := phys i
    exact ⟨_,heat_law D sa nn,step⟩
  choose R good step using clocks
  have h := shrinking S p inj v R good z a ha az (by simpa only [step] using obs)
    (fun i => (q i:ℝ)*a i) (fun i => mul_nonneg (Nat.cast_nonneg _) (ha i).le) short
  simpa only [fun i => (semigroup_block_power (good i).flow (ha i).le (q i)).symm,step] using h

include p inj ha az phys in
theorem first_tick
    (obs : ∀ k : ℕ, Tendsto (gridPair T a z k) atTop (𝓝 (inner ℂ v (S k v)).re)) :
    Tendsto (fun i => ‖z i - T i (z i)‖) atTop (𝓝 0) := by
  simpa using lattice S p inj v z a ha az T phys obs (fun _ => 1) (by simpa using az)

#print axioms shrinking
#print axioms heat_law
#print axioms lattice
#print axioms first_tick
end ShortTime

