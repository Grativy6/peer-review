import WilsonRun

/-!
One set of Wilson transfers for both experiments. The reference
observable compares two endpoints under the actual path law.
The slab experiment pays for simultaneous displacement of disjoint
pairs. The inner limit is over volume at each fixed depth.
-/
open MeasureTheory ProbabilityTheory Filter YM.Blocking YM.OperatorForm YM.PhysicalTime
  YM.Wilson YM.Wilson.TorusProbe YM.Marginal YM.Flux YM.Variational135
  Refresh TurnBack
open scoped ProbabilityTheory InnerProductSpace ComplexOrder Topology
noncomputable section
namespace LongClock
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 490000
local notation "μ₂" => suHaar 2
local notation "π₂" => defining 2
local notation "hπ₂" => MatrixFamily.rep_continuous (definingFamily 2)

open YM.Mosco Real Set
attribute [local instance] full

variable {u : ℕ → ℝ} {A : ℝ} (B : Family u A)

abbrev series (q : ℕ × ℕ) := Space (cell q)
abbrev mesh (A : ℝ) (q : ℕ × ℕ) := spacing A (cell q)
abbrev beta (u : ℕ → ℝ) (q : ℕ × ℕ) := coupling u (cell q)
abbrev trans (q : ℕ × ℕ) := B.T (cell q)

variable (v : ∀ q, series q)

def see (n : ℕ) := sample (trans B) (mesh A) v n
def norm2 (q : ℕ × ℕ) := mass (trans B q) (v q) (mesh A q)
def reference (q : ℕ × ℕ) :=
  arms (B.d (cell q)) (hot (trans B q) (mesh A q) (v q)) (k (mesh A q))

theorem reference_limit {x y z : ℝ}
    (one : Tendsto (see B v 1) resolution (𝓝 x))
    (two : Tendsto (see B v 2) resolution (𝓝 y))
    (four : Tendsto (see B v 4) resolution (𝓝 z)) :
    Tendsto (reference B v) resolution (𝓝 (2*(y-z))) := by
  have transfer (n : ℕ) (hn : 2 ≤ n) {a : ℝ} (h : Tendsto (see B v n) resolution (𝓝 a)) :=
    rounded (trans B) (mesh A) v (fun q => B.spacing_pos (cell q)) (mesh_zero A)
      (fun q => B.law (cell q)) one n hn h
  apply (((transfer 2 le_rfl two).sub (transfer 4 (by decide) four)).const_mul 2).congr
  intro q
  exact (B.arms (cell q) (v q)).symm

theorem separation {x y z : ℝ} (hy : 0 < y) (hz : z < y)
    (one : Tendsto (see B v 1) resolution (𝓝 x))
    (two : Tendsto (see B v 2) resolution (𝓝 y))
    (four : Tendsto (see B v 4) resolution (𝓝 z)) (τ : ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ q in resolution,
      0 < norm2 B v q ∧ δ*norm2 B v q < reference B v q ∧
      ∀ {J K L : Type*} [NormedAddCommGroup J] [InnerProductSpace ℝ J] [CompleteSpace J]
        [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]
        [NormedAddCommGroup L] [InnerProductSpace ℝ L] [CompleteSpace L] (s D : ℝ),
        Slab (trans B q) (v q) J K L (mesh A q) (beta u q) s D →
        mesh A q*beta u q*s^2 ≤ τ → D < δ*norm2 B v q := by
  let δ := (y-z)/y
  have h := sub_pos.mpr hz
  have hp : 0 < δ := div_pos h hy
  have lt : δ*y < 2*(y-z) := by unfold δ;rw [div_mul_cancel₀ _ hy.ne'];linarith only [h]
  have c := (live (trans B) (mesh A) v (fun q => B.spacing_pos (cell q)) (mesh_zero A)
    (fun q => B.law (cell q)) hy one two).1
  have no := too_short (trans B) (mesh A) (beta u) v (fun q => B.spacing_pos (cell q))
    (mesh_zero A) (fun q => B.law (cell q)) hy one two τ hp
  refine ⟨δ,hp,?_⟩
  filter_upwards [c.eventually (lt_mem_nhds hy),
    (c.const_mul δ).eventually_lt (reference_limit B v one two four) lt,no] with q pos gt low
  exact ⟨pos,gt,low⟩

variable {X : Type*} [AddCommGroup X] [Module ℂ X]
    (p : PositiveForm X) (L : ℝ → X →ₗ[ℂ] X) (o : X)
    (D : p.Space →ₗ.[ℂ] p.Space) (sa : IsSelfAdjoint D)
    (nn : ∀ z : D.domain, 0 ≤ (inner ℂ z.val (D z)).re)
    (unit : p.q o o = 1) (ker : D.ker = ℂ ∙ p.insert o)
    (act : ∀ t, 0 ≤ t → ∀ y, heatFlow D sa nn t (p.insert y) = p.insert (L t y))

include unit ker act in
theorem per_word (x : X) (hy : 0 < p.connectedValue L o x 2)
    (matchAt : ∀ t ∈ ({1,2,4} : Set ℕ), Tendsto (see B v t) resolution
      (𝓝 (p.connectedValue L o x t))) (τ : ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ q in resolution,
      δ*norm2 B v q < reference B v q ∧
      ∀ {J K W : Type*} [NormedAddCommGroup J] [InnerProductSpace ℝ J] [CompleteSpace J]
        [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]
        [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W] (s m : ℝ),
        Slab (trans B q) (v q) J K W (mesh A q) (beta u q) s m →
        mesh A q*beta u q*s^2 ≤ τ → m < δ*norm2 B v q := by
  have e := strict p L o D sa nn unit ker act x hy
  unfold moved at e
  have hz : p.connectedValue L o x 4 < p.connectedValue L o x 2 := by linarith
  have f := matchAt 1 (by simp)
  have g := matchAt 2 (by simp)
  have h := matchAt 4 (by simp)
  norm_num at f g h
  obtain ⟨b,hb,tests⟩ := separation B v hy hz f g h τ
  exact ⟨b,hb,tests.mono fun _ k => k.2⟩

variable (Q : Set X) (dense : p.FormDense Q)
    (nonzero : ∃ x : X, 0 < p.connectedValue L o x 1)
    (V : X → ∀ q, series q)
    (one : ∀ x ∈ Q, Tendsto (see B (V x) 1) resolution (𝓝 (p.connectedValue L o x 1)))
    (two : ∀ x ∈ Q, Tendsto (see B (V x) 2) resolution (𝓝 (p.connectedValue L o x 2)))

include unit ker act dense nonzero one two in
set_option maxHeartbeats 7000000 in
theorem sufficient (J K W : ℕ × ℕ → Type*)
    [∀ i, NormedAddCommGroup (J i)] [∀ i, InnerProductSpace ℝ (J i)] [∀ i, CompleteSpace (J i)]
    [∀ i, NormedAddCommGroup (K i)] [∀ i, InnerProductSpace ℝ (K i)] [∀ i, CompleteSpace (K i)]
    [∀ i, NormedAddCommGroup (W i)] [∀ i, InnerProductSpace ℝ (W i)] [∀ i, CompleteSpace (W i)]
    {m δ R : ℝ} (hm : 0 < m) (room : 16*m*R < δ)
    (motion : ∀ x ∈ Q, 0 < p.connectedValue L o x 2 →
      ∃ᶠ q in resolution, ∃ s h,
        Slab (trans B q) (V x q) (J q) (K q) (W q) (mesh A q) (beta u q) s h ∧
        mesh A q*√(beta u q)*s ≤ R ∧ δ*norm2 B (V x) q ≤ h) :
    ContinuumSpectralConclusion D sa (heatFlow D sa nn) (p.insert o) m := by
  apply (Later.two p L o D sa nn unit ker act Q dense m hm nonzero).mpr
  intro x hx
  by_cases hz : 0 < p.connectedValue L o x 2
  · exact longer (trans B) (mesh A) (beta u) (V x) (fun q => B.spacing_pos (cell q))
      (mesh_zero A) (fun q => B.law (cell q)) hz (one x hx) (two x hx) J K W hm room
      (motion x hx hz)
  have h : 0 ≤ p.connectedValue L o x 1 := by
    rw [PhysicalCap.centering p L o D sa nn unit ker act _ _ zero_le_one,
      PhysicalCap.half (ShortTime.heat_law D sa nn) _ _ zero_le_one]
    exact sq_nonneg _
  exact (le_of_not_gt hz).trans (mul_nonneg h (exp_pos _).le)

#print axioms reference_limit
#print axioms separation
#print axioms per_word
#print axioms sufficient
end LongClock

