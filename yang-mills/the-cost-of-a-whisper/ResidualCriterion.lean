import ResidualSample
/-!
At fixed m, an equivalence for one prescribed choice of the comparison
vectors and their residuals. The good cutoff can depend on the word
and tolerance. The zero-time normalization is the original one.
-/
open Filter Set YM.PhysicalTime YM.Wilson YM.OperatorForm YM.Mosco
open scoped Topology InnerProductSpace
noncomputable section
namespace ResidualSample

variable {X : Type*} [AddCommGroup X] [Module ℂ X]
    (p : PositiveForm X) (L : ℝ → X →ₗ[ℂ] X) (o : X)
    (D : p.Space →ₗ.[ℂ] p.Space) (sa : IsSelfAdjoint D)
    (nn : ∀ u : D.domain, 0 ≤ (inner ℂ u.val (D u)).re)
    (unit : p.q o o = 1) (ker : D.ker = ℂ ∙ p.insert o)
    (act : ∀ t, 0 ≤ t → ∀ y, heatFlow D sa nn t (p.insert y) = p.insert (L t y))

include unit ker act in
theorem necessary {m : ℝ}
    (gap : ContinuumSpectralConclusion D sa (heatFlow D sa nn) (p.insert o) m) (x : X) :
    p.connectedValue L o x 1 ≤ p.connectedValue L o x 0 * Real.exp (-m) := by
  let v := p.insert x - kernelProjection D sa (p.insert x)
  have b := (centeredDecay_iff D sa m).mp gap.2.2.1.2.2.2 1 zero_le_one v
    (sub_kernelProjection_mem_orthogonal D sa _)
  rw [mul_one] at b
  have val := PhysicalCap.centering p L o D sa nn unit ker act
  rw [val _ _ zero_le_one,val _ _ le_rfl,(heat_laws D sa nn).1.zero_apply]
  have r : (inner ℂ v v).re = ‖v‖^2 := (norm_sq_eq_re_inner (𝕜:=ℂ) v).symm
  rw [r]
  exact ((Complex.re_le_norm _).trans ((norm_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_left b (norm_nonneg v)))).trans_eq (by ring)

variable {V : ℕ → Type*} [∀ i, NormedAddCommGroup (V i)] [∀ i, InnerProductSpace ℂ (V i)]
    [∀ i, CompleteSpace (V i)] (T : ∀ i, V i →L[ℂ] V i) (a : ℕ → ℝ)
    (ha : ∀ i, 0 < a i) (az : Tendsto a atTop (𝓝 0))
    (phys : ∀ i, ∃ ω : V i, ∃ H : V i →ₗ.[ℂ] V i, VacuumHamiltonian (T i) (a i) ω H)
    (A : Set X) (dense : p.FormDense A)
    (z y : X → ∀ i, V i)

def Passes (m : ℝ) : Prop :=
  ∀ x ∈ A, ∀ ε : ℝ, 0 < ε → ∃ᶠ i in atTop,
    gridPair T a (y x) 1 i ≤ ‖z x i‖^2 * Real.exp (-m) + ε

include unit ker act ha az phys dense in
set_option maxHeartbeats 3200000 in
theorem criterion
    (zero : ∀ x ∈ A, Tendsto (fun i => ‖z x i‖^2) atTop (𝓝 (p.connectedValue L o x 0)))
    (one : ∀ x ∈ A, Tendsto (gridPair T a (z x) 1) atTop (𝓝 (p.connectedValue L o x 1)))
    (quiet : ∀ x ∈ A, Tendsto (fun i => ‖T i (z x i-y x i)‖) atTop (𝓝 0))
    (exc : ∃ x ∈ A, ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ i in atTop, δ ≤ ‖z x i‖^2)
    (m : ℝ) (hm : 0 < m) :
    ContinuumSpectralConclusion D sa (heatFlow D sa nn) (p.insert o) m ↔
      Passes T a A z y m := by
  have h (x : X) (hx : x ∈ A) := sparse_iff
    (unchanged T a ha az phys _ _ (one x hx) (quiet x hx)) ((zero x hx).mul_const (Real.exp (-m)))
  constructor
  · intro gap x hx
    exact (h x hx).mp (necessary p L o D sa nn unit ker act gap x)
  · intro test
    obtain ⟨x,hx,δ,hd,hδ⟩ := exc
    exact PhysicalCap.one p L o D sa nn unit ker act A dense m hm
      (fun u hu => (h u hu).mpr (test u hu)) ⟨x,hd.trans_le (ge_of_tendsto (zero x hx) hδ)⟩

include unit ker act ha az phys in
theorem all_short (x : X)
    (obs : ∀ k : ℕ, Tendsto (gridPair T a (z x) k) atTop (𝓝 (p.connectedValue L o x k)))
    (q : ℕ → ℕ) (short : Tendsto (fun i => (q i:ℝ)*a i) atTop (𝓝 0)) :
    Tendsto (fun i => ‖z x i - (T i ^ q i) (z x i)‖) atTop (𝓝 0) := by
  let v := p.insert x - kernelProjection D sa (p.insert x)
  obtain ⟨sg,gen⟩ := heat_laws D sa nn
  have inj := selfAdjoint_semigroup_injective sg D sa gen zero_le_one
  apply ShortTime.lattice _ (ShortTime.heat_law D sa nn) inj v (z x) a ha az T phys _ q short
  intro k
  have f := obs k
  rw [PhysicalCap.centering p L o D sa nn unit ker act _ _ (Nat.cast_nonneg _)] at f
  exact f

#print axioms necessary
#print axioms criterion
#print axioms all_short
end ResidualSample

