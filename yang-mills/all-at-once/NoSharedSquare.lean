import TurningCost
import WilsonSparseTorus
/-! A mixed difference vanishes when no square contains both links. -/
open MeasureTheory YM.Wilson BothTurns
open scoped InnerProductSpace ComplexOrder
noncomputable section
namespace AllAtOnce
set_option maxHeartbeats 2600000
variable {G W : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
    (π : G →* (W ≃ₗᵢ[ℂ] W)) (hπ : ∀ w, Continuous (fun g => π g w))
    {N : ℕ} [NeZero N] (β : ℝ)
local notation "E" => TorusEdges N
local notation "B" => torusPotential π hπ N β false
local notation "K" => slabKernel π hπ β B

def turn (e : E) (g : G) := Function.update (1 : E → G) e g

omit [TopologicalSpace G] [IsTopologicalGroup G] [NeZero N] in
theorem outside {e r : E} (g : G) (x : E → G) (h : r ≠ e) :
    (turn e g*x) r = x r := by simp [turn,h]

omit [TopologicalSpace G] [IsTopologicalGroup G] [NeZero N] in
theorem commute {e f : E} (ne : e ≠ f) (g h : G) :
    turn e g * turn f h = turn f h * turn e g := by
  ext j
  by_cases k : j = e
  · subst j; simp [turn,ne]
  simp [turn,k]

omit [TopologicalSpace G] [IsTopologicalGroup G] [FiniteDimensional ℂ W] in
theorem temporal_cross {e f : E} (ne : e ≠ f) (g h : G) (x y : E → G) :
    slabScore π (turn e g*(turn f h*x)) y + slabScore π x y =
      slabScore π (turn e g*x) y + slabScore π (turn f h*x) y := by
  simp only [slabScore,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  by_cases eq : j=e
  · subst j
    rw [Pi.mul_apply (turn e g),outside _ _ ne,Pi.mul_apply (turn e g)]
  rw [outside _ _ eq,outside g x eq,add_comm]

theorem space_cross {D : Set E} (sp : SparseColumns D)
    {e f : E} (le : e ∈ D) (lf : f ∈ D) (ne : e ≠ f) (g h : G) (x : E → G) :
    B (turn e g*(turn f h*x)) + B x = B (turn e g*x) + B (turn f h*x) := by
  let val := fun (p : TorusSquares N) (y : E → G) =>
    β * wilsonTerm π (sliceSquare torusShift y p.1 p.2.val.1 p.2.val.2)
  have expand (y : E → G) : B y = ∑ p, val p y := by
    simp only [torusPotential,spatialPotential,ContinuousMap.coe_mk,torusOffset,
      Bool.false_eq_true,ite_false,add_zero,plaquetteAction,plaquette_trace_eq,
      torusLoop_holonomy,Finset.mul_sum,val,wilsonTerm]
  have away (p) (y : E → G) (a : E) (g : G) (off : a ∉ faceLinks p) :
      val p (turn a g*y) = val p y := by
    have k (u : E) (mem : u ∈ faceLinks p) : (turn a g*y) u = y u :=
      outside g y (show u ≠ a from fun eq => off (eq ▸ mem))
    unfold val sliceSquare
    rw [k _ (by simp [faceLinks]),k _ (by simp [faceLinks]),
      k _ (by simp [faceLinks]),k _ (by simp [faceLinks])]
  simp only [expand,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro p _
  by_cases mem : e ∈ faceLinks p
  · have off : f ∉ faceLinks p := fun k => ne (sp p ⟨le,mem⟩ ⟨lf,k⟩)
    rw [← mul_assoc,commute ne,mul_assoc,away _ _ _ _ off,away p x f h off]
  rw [away _ _ _ _ mem,away _ _ _ _ mem,add_comm]

theorem slab_cross {D : Set E} (sp : SparseColumns D)
    {e f : E} (le : e ∈ D) (lf : f ∈ D) (ne : e ≠ f) (g h : G) (x y : E → G) :
    (K (turn e g*(turn f h*x)) y).re * (K x y).re =
      (K (turn e g*x) y).re * (K (turn f h*x) y).re := by
  have a (z : E → G) :
      (K z y).re = Real.exp (-B z/2 + β*slabScore π z y + -B y/2) := by
    rw [slab_score_eq,← Complex.ofReal_mul,← Complex.ofReal_mul,
      Complex.ofReal_re,Real.exp_add,Real.exp_add]
  rw [a,a,a,a,← Real.exp_add,← Real.exp_add]
  congr 1
  linarith only [space_cross π hπ β sp le lf ne g h x,
    congrArg (fun r : ℝ => β*r) (temporal_cross π ne g h x y)]

#print axioms outside
#print axioms commute
#print axioms temporal_cross
#print axioms space_cross
#print axioms slab_cross
end AllAtOnce
