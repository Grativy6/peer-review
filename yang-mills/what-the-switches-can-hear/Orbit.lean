import LatePair
/-! A real mask is constant along all the rotations its permissions forbid.
Average a signed density along that compact orbit before taking absolute values. -/
open MeasureTheory BothTurns
open scoped Topology
noncomputable section
namespace Pool
set_option maxHeartbeats 1200000
variable {X : Type*} [Group X] [TopologicalSpace X] [IsTopologicalGroup X]
    [CompactSpace X] [T2Space X] [SecondCountableTopology X]
    [MeasurableSpace X] [BorelSpace X]

def Fixed (s : Set X) (f : X → ℝ) := ∀ k ∈ s, ∀ x, f (k*x) = f x

def stabilizer (f : X → ℝ) : Subgroup X where
  carrier := {k | ∀ x, f (k*x) = f x}
  one_mem' := by intro x; simp
  mul_mem' := by
    intro a b ha hb x
    rw [mul_assoc, ha, hb]
  inv_mem' := by
    intro a ha x
    exact (show f x = f (a⁻¹*x) by simpa using ha (a⁻¹*x)).symm

def groupOf (s : Set X) := (Subgroup.closure s).topologicalClosure

instance compactGroup (s : Set X) : CompactSpace (groupOf s) :=
  isCompact_iff_compactSpace.mp (Subgroup.isClosed_topologicalClosure _).isCompact

omit [CompactSpace X] [T2Space X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X] in
theorem generates {s : Set X} {k : X} (h : k ∈ s) : k ∈ groupOf s :=
  (Subgroup.closure s).le_topologicalClosure (Subgroup.subset_closure h)

omit [CompactSpace X] [T2Space X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X] in
theorem extend {s : Set X} {f : X → ℝ} (cf : Continuous f) (ok : Fixed s f) :
    ∀ k : groupOf s, ∀ x, f (k.val*x) = f x := by
  have cl : IsClosed (↑(stabilizer f) : Set X) := by
    change IsClosed {k : X | ∀ x, f (k*x) = f x}
    rw [Set.ofPred_forall]
    exact isClosed_iInter fun x => isClosed_eq (cf.comp (continuous_id.mul continuous_const)) continuous_const
  have sub : groupOf s ≤ stabilizer f :=
    (Subgroup.closure s).topologicalClosure_minimal ((Subgroup.closure_le _).mpr ok) cl
  exact fun k => sub k.property

abbrev uniform (s : Set X) : Measure (groupOf s) := Measure.haarMeasure ⊤

instance normalized (s : Set X) : IsProbabilityMeasure (uniform s) where
  measure_univ := Measure.haarMeasure_self (K₀ := (⊤ : TopologicalSpace.PositiveCompacts (groupOf s)))

def avg (s : Set X) (g : X → ℝ) (x : X) :=
  ∫ k : groupOf s, g (k.val⁻¹*x) ∂uniform s

theorem smooth (s : Set X) {g : X → ℝ} (c : Continuous g) : Continuous (avg s g) := by
  have t : Continuous (Function.uncurry (fun (x : X) (k : groupOf s) => g (k.val⁻¹*x))) := by
    unfold Function.uncurry
    fun_prop
  unfold avg
  simpa only [Measure.restrict_univ] using
    (continuous_parametric_integral_of_continuous (μ := uniform s) t isCompact_univ)

omit [T2Space X] [SecondCountableTopology X] in
theorem stable (s : Set X) (g : X → ℝ) : Fixed s (avg s g) := by
  intro h mem x
  let a : groupOf s := ⟨h, generates mem⟩
  have r := integral_mul_left_eq_self (μ := uniform s)
    (fun k : groupOf s => g (k.val⁻¹*(h*x))) a
  unfold avg
  rw [← r]
  apply integral_congr_ae
  filter_upwards with k
  change g ((h*k.val)⁻¹*(h*x)) = _
  rw [mul_inv_rev,mul_assoc,inv_mul_cancel_left]

variable (ν : Measure X) [IsProbabilityMeasure ν] [ν.IsMulLeftInvariant]

omit [T2Space X] in
theorem project {s : Set X} {g f : X → ℝ} (cg : Continuous g) (cf : Continuous f)
    (ok : Fixed s f) :
    (∫ x, f x * avg s g x ∂ν) = ∫ x, f x * g x ∂ν := by
  have co : Continuous (Function.uncurry (fun (x : X) (k : groupOf s) => f x * g (k.val⁻¹*x))) := by
    unfold Function.uncurry
    fun_prop
  have one (k : groupOf s) :
      (∫ x, f x * g (k.val⁻¹*x) ∂ν) = ∫ x, f x * g x ∂ν := by
    rw [← integral_mul_left_eq_self (μ:=ν) (fun x => f x * g (k.val⁻¹*x)) k.val]
    apply integral_congr_ae
    filter_upwards with x
    rw [extend cf ok k, inv_mul_cancel_left]
  unfold avg
  simp_rw [← integral_const_mul]
  rw [integral_integral_swap (int (ν.prod (uniform s)) co)]
  simp_rw [one]
  simp

#print axioms extend
#print axioms smooth
#print axioms stable
#print axioms project
end Pool
