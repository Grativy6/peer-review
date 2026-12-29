import LowWindow

/-!
Room for different state spaces at every scale. No bound on their spatial
volume or the dimension of the retained spaces occurs in this estimate.
-/
noncomputable section
open Filter Real YM.Blocking YM.Mosco YM.Wilson YM.Transfer YM.PhysicalTime YM.OperatorForm
open scoped Topology InnerProductSpace NNReal
namespace ProbeBridge
variable {ι : Type*} {l : Filter ι} {a : ι → ℝ}

theorem capture_limit (az : Tendsto a l (𝓝 0)) (E m : ℝ) :
    Tendsto (fun i => exp (a i*E)*(a i*m/2)) l (𝓝 0) := by
  simpa using ((az.mul_const E).rexp.mul ((az.mul_const m).div_const 2))

theorem necessary_limit (az : Tendsto a l (𝓝 0)) (ha : ∀ i, 0 < a i) (m : ℝ) :
    Tendsto (fun i => normalizedGap (a i) m) l (𝓝 m) := by
  have h : Tendsto (fun i => transferMultiplier (a i) m * m) l (𝓝 m) := by
    unfold transferMultiplier
    simpa using (az.mul_const m).neg.rexp.mul_const m
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le h tendsto_const_nhds
    (fun i => (normalizedGap_bounds (ha i)).1)
    (fun i => (normalizedGap_bounds (ha i)).2)

variable {V : ι → Type*} [∀ i, NormedAddCommGroup (V i)]
    [∀ i, InnerProductSpace ℂ (V i)] [∀ i, CompleteSpace (V i)]
    (S : ∀ i, V i →L[ℂ] V i) (D : ∀ i, V i →ₗ.[ℂ] V i) (Ω : ∀ i, V i)
    (L : ∀ i, Submodule ℂ (V i))

/-- Uniform over all states in the stated spectral band, including when
the band dimension grows. The approximation preserves centering. -/
theorem uniform_band {m : ℝ} (hm : 0 < m)
    (ha : ∀ i, 0 < a i) (az : Tendsto a l (𝓝 0))
    (sa : ∀ i, IsSelfAdjoint (D i))
    (nn : ∀ i, ∀ u : (D i).domain, 0 ≤ (inner ℂ u.val (D i u)).re)
    (step : ∀ i, heatFlow (D i) (sa i) (nn i) (a i) = S i)
    (read : ∀ᶠ i in l, ReadsBand (S i) (D i) (Ω i) (L i) (a i) m)
    (E : ℝ≥0) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ i in l, ∀ v : V i, inner ℂ (Ω i) v = 0 →
      window (D i) (sa i) (nn i) E v = v →
      ∃ x ∈ L i, inner ℂ (Ω i) x = 0 ∧ ‖v-x‖ ≤ δ*‖v‖ := by
  filter_upwards [read,(capture_limit az E m).eventually (gt_mem_nhds hδ)] with i h small
  intro v vc band
  have mem := h.1
  obtain ⟨fd,cap⟩ := from_readout (D i) (sa i) (nn i) (S i) (Ω i) (L i)
    (ha i) hm (step i) h
  let x := (L i).starProjection v
  have ort : inner ℂ (Ω i) (v-x) = 0 :=
    Submodule.inner_right_of_mem_orthogonal mem (Submodule.sub_starProjection_mem_orthogonal _)
  rw [inner_sub_right,vc,zero_sub,neg_eq_zero] at ort
  refine ⟨x,(L i).starProjection_apply_mem v,ort,?_⟩
  exact (cap E v band).trans (mul_le_mul_of_nonneg_right (le_of_lt small) (norm_nonneg v))

/-- Uniform lower bounds can be recovered from the probes at the same
asymptotic rate, by testing every smaller target on its own finite spaces. -/
theorem recover_rate {m : ℝ}
    (ha : ∀ i, 0 < a i) (az : Tendsto a l (𝓝 0))
    (read : ∀ᶠ i in l, ReadsBand (S i) (D i) (Ω i) (L i) (a i) m) :
    ((∀ᶠ i in l, ∀ x ∈ L i, inner ℂ (Ω i) x = 0 →
        m*‖x‖^2 ≤ transferForm (a i) (S i) x) →
      ∀ᶠ i in l, m ≤ sInf (positiveEnergies (D i))) ∧
    ((∀ᶠ i in l, m ≤ sInf (positiveEnergies (D i))) →
      ∀ r < m, ∀ᶠ i in l, ∀ x ∈ L i, inner ℂ (Ω i) x = 0 →
        r*‖x‖^2 ≤ transferForm (a i) (S i) x) := by
  constructor
  · intro tests
    filter_upwards [read, tests] with i h test
    obtain ⟨_,_,_,_,_,forward,_⟩ := h
    exact (forward test).1
  · intro lower r hr
    filter_upwards [read,lower,(necessary_limit az ha m).eventually (lt_mem_nhds hr)] with i h lo small
    obtain ⟨_,_,_,_,_,_,back⟩ := h
    intro x hx hu
    exact (mul_le_mul_of_nonneg_right (le_of_lt small) (sq_nonneg _)).trans (back lo x hx hu)

#print axioms capture_limit
#print axioms necessary_limit
#print axioms uniform_band
#print axioms recover_rate
end ProbeBridge

