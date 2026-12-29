import MotionScale
import WilsonPressureSchedule
/-!
Use the release's SU(2) stationary family on ALL its compatible
volumes. PhysicalRunning is an input. The estimate itself is
uniform in the coefficient and comes before any field match.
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

open Real

abbrev Space (i : Domains) := torusSector μ₂ (YM.Variational135.side i)

local instance full (i : Domains) : CompleteSpace (Space i) :=
  (fixed_closed (gaugeRep (Prod.fst : TorusEdges (YM.Variational135.side i) →
    Torus3 (YM.Variational135.side i)) (endPoint torusShift) μ₂)).completeSpace_coe

structure Family (u : ℕ → ℝ) (A : ℝ) where
  d : ∀ i, Slice μ₂ π₂ hπ₂ (coupling u i) false (YM.Variational135.side i)
  T : ∀ i, Space i →L[ℂ] Space i
  ω : ∀ i, Space i
  D : ∀ i, Space i →ₗ.[ℂ] Space i
  step : ∀ i, IsWilsonStep μ₂ π₂ hπ₂ (YM.Variational135.side i) (coupling u i) false (T i)
  un : ∀ i, ‖ω i‖ = 1
  vac : ∀ i, (ω i).val = ContinuousMap.toLp 2
    (productHaar (TorusEdges (YM.Variational135.side i)) μ₂) ℂ (d i).Ω
  physical : ∀ i, VacuumHamiltonian (T i) (spacing A i) (ω i) (D i)
  stationary : ∀ i, stationaryRP (d i)
  spacing_pos : ∀ i, 0 < spacing A i
  coupling_pos : ∀ i, 0 < coupling u i

variable {u : ℕ → ℝ} {A : ℝ}

theorem leading {b₀ : ℝ} (hA : 0 < A) (running : PhysicalRunning 2 A b₀ u) :
    Tendsto (fun n : ℕ => (4/(u n)^2)/(n:ℝ)) atTop (𝓝 (8*b₀*log 2)) := by
  have h := (running.horizon (by norm_num) hA).leading.const_mul 4
  rw [show 4*(2*(b₀*log 2)) = 8*b₀*log 2 by ring] at h
  apply h.congr
  intro n
  simp only [← mul_div_assoc,mul_one]

set_option maxHeartbeats 7200000 in
theorem running_family (hu : ∀ n, 0 < u n) (hA : 0 < A) {b₀ : ℝ} (hb : 0 < b₀)
    (running : PhysicalRunning 2 A b₀ u) :
    Nonempty (Family u A) ∧
      Tendsto (fun n : ℕ => (4/(u n)^2)/(n:ℝ)) atTop (𝓝 (8*b₀*log 2)) := by
  obtain ⟨d,T,ω,D,_,_,data,_⟩ := YM.I34.su2_running_test u hu A hA hb running
  refine ⟨⟨⟨d,T,ω,D,fun i => (data i).1,fun i => (data i).2.1,fun i => (data i).2.2.1,
    fun i => (data i).2.2.2.1,fun i => (data i).2.2.2.2.2.1,?_,?_⟩⟩,leading hA running⟩
  · intro i
    unfold spacing
    positivity
  · intro i
    unfold coupling
    exact div_pos (by norm_num) (pow_pos (hu _) _)

theorem Family.law (B : Family u A) (i : Domains) :
    ∃ ω : Space i, ∃ H : Space i →ₗ.[ℂ] Space i, VacuumHamiltonian (B.T i) (spacing A i) ω H :=
  ⟨_,_,B.physical i⟩

theorem Family.bound (B : Family u A) (i : Domains) (z : Space i)
    {J K L : Type*} [NormedAddCommGroup J] [InnerProductSpace ℝ J] [CompleteSpace J]
    [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]
    [NormedAddCommGroup L] [InnerProductSpace ℝ L] [CompleteSpace L]
    {s D : ℝ} (input : Slab (B.T i) z J K L (spacing A i) (coupling u i) s D)
    {τ : ℝ} (short : spacing A i * coupling u i * s^2 ≤ τ) :
    D ≤ (64*spacing A i + 16*√(spacing A i*τ)) *
      returnAt (B.T i) z (k (spacing A i)) :=
  ceiling _ _ (B.spacing_pos i) (B.law i) input _ short

theorem Family.arms (B : Family u A) (i : Domains) (z : Space i) :
    LongClock.arms (B.d i) (hot (B.T i) (spacing A i) z) (k (spacing A i)) =
    2*(returnAt (B.T i) z (2*k (spacing A i)) - returnAt (B.T i) z (4*k (spacing A i))) :=
  twice_heated (B.d i) (B.step i) (B.spacing_pos i) (B.law i) z

/-- All compatible side counts, with volume taken to infinity inside the mesh limit. -/
def cell (q : ℕ × ℕ) : Domains :=
  ⟨(q.1,(q.2+2)*2^q.1),dvd_mul_left _ _,Nat.mul_le_mul_right _ (by omega : 2 ≤ q.2+2)⟩

def resolution : Filter (ℕ × ℕ) := (atTop : Filter ℕ).curry atTop

theorem nested (P : ℕ × ℕ → Prop) :
    (∀ᶠ q in resolution, P q) ↔ ∀ᶠ n : ℕ in atTop, ∀ᶠ m : ℕ in atTop, P (n,m) :=
  eventually_curry_iff

theorem mesh_zero (A : ℝ) : Tendsto (fun q => spacing A (cell q)) resolution (𝓝 0) := by
  have pow : Tendsto (fun n : ℕ => A/(2:ℝ)^n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))
  apply tendsto_def.mpr
  intro s hs
  apply (nested _).mpr
  filter_upwards [pow.eventually hs] with n h
  exact Eventually.of_forall (fun _ => h)

theorem length (A : ℝ) (q : ℕ × ℕ) :
    spacing A (cell q) * YM.Variational135.side (cell q) = A*(q.2+2) := by
  change A/(2:ℝ)^q.1 * ((↑((q.2+2)*2^q.1:ℕ)):ℝ) = _
  push_cast
  field_simp

#print axioms leading
#print axioms running_family
#print axioms Family.law
#print axioms Family.bound
#print axioms Family.arms
#print axioms nested
#print axioms mesh_zero
#print axioms length
end LongClock

