import Obstruction
/-!
Check that the specific costly probe can be absent from all the
plaquette words. The release's CenterWordWindows.word_selection
provides spectral exclusion once the sign has been proved.
-/
noncomputable section
open MeasureTheory ProbabilityTheory Module Filter YM.Blocking YM.Wilson YM.Wilson.TorusProbe
  YM.Wilson.CenterSeam YM.Flux YM.Spin130 YM.OperatorForm YM.PhysicalTime YM.Wind146
open scoped InnerProductSpace ComplexOrder Classical ProbabilityTheory
namespace SixRoutes
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 240000
local notation "G" => SU 2
local notation "V" => EuclideanSpace ℂ (Fin 2)
local notation "v₀" => EuclideanSpace.basisFun (Fin 2) ℂ (0 : Fin 2)
local notation "π₂" => defining 2
local notation "hπ₂" => MatrixFamily.rep_continuous (definingFamily 2)
local notation "W" => wilsonTerm π₂
variable {N : ℕ}
local notation "X" => TorusEdges N → G
local notation "Z" => z 1 ^ 1
local notation "gAct" => gaugeAction (Prod.fst : TorusEdges N → Torus3 N) (endPoint torusShift)

open YM.Transfer YM.LocalGap YM.Mosco
open scoped NNReal
variable [NeZero N]
variable {β : ℝ} {r : Bool}
local notation "μ₂" => suHaar 2
local notation "ν" => productHaar (TorusEdges N) μ₂
local notation "K" => slabKernel π₂ hπ₂ β (torusPotential π₂ hπ₂ N β r)
local notation "A" => kernelOperator ν K
local notation "Γ" => gaugeRep (Prod.fst : TorusEdges N → Torus3 N) (endPoint torusShift) μ₂

local notation "S" => torusSector μ₂ N
local notation "J" => ContinuousMap.toLp 2 ν ℂ


theorem invisible [CompleteSpace (torusSector (suHaar 2) N)] (d : Slice μ₂ π₂ hπ₂ β r N) (hb : 0 < β) {a : ℝ} (ha : 0 < a)
    {T : S →L[ℂ] S} {ω v : S} {D : S →ₗ.[ℂ] S}
    (step : IsWilsonStep μ₂ π₂ hπ₂ N β r T) (w : ω.val = J d.Ω)
    (phys : VacuumHamiltonian T a ω D) (sa : IsSelfAdjoint D)
    (nn : ∀ u : D.domain, 0 ≤ (inner ℂ u.val (D u)).re)
    (flip : ∃ k, mirror k v = -v)
    (n : ℕ) (F : Fin (n+1) → SliceTest X)
    (gauge : ∀ i g x, F i (gAct g x) = F i x)
    (neutral : ∀ k i x, F i (shift k 0 Z x) = F i x) :
    let p := YM.LocalGap.centered ω (word μ₂ π₂ hπ₂ β r n F gauge ω)
    (∀ t, 0 ≤ t → inner ℂ p (heatFlow D sa nn t v) = 0) ∧
    (∀ B : Set ℝ≥0, MeasurableSet B → inner ℂ p (energyProjection D sa nn B v) = 0) := by
  obtain ⟨k,h⟩ := flip
  exact (word_selection k 0 Z central μ₂ π₂ hπ₂ β r su_two_faithful hb d ha step w phys
    sa nn n F gauge (neutral k)).2.2 v (-1) (by norm_num) (by rw [neg_one_smul];exact h)

theorem face_neutral (n : ℕ) (p : Fin (n+1) → TorusSquares N) :
    let F := fun i => CenterSeam.face π₂ hπ₂ (p i)
    (∀ i g x, F i (gAct g x) = F i x) ∧
    (∀ k i x, F i (shift k 0 Z x) = F i x) :=
  ⟨fun i => (face_fixed 0 0 Z central π₂ hπ₂ (p i)).1,
   fun k i => (face_fixed k 0 Z central π₂ hπ₂ (p i)).2⟩

#print axioms invisible
#print axioms face_neutral
end SixRoutes

