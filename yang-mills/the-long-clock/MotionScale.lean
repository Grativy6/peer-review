import ArmLimit
/-!
A volume-free upper bound at each cutoff. Any nonzero relative
motion of a live signal requires a time of order at least
one over a times the square root of beta.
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
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (T : H →L[ℂ] H) (v : H) {a β s D : ℝ}
    (ha : 0 < a) (laws : ∃ ω : H, ∃ M : H →ₗ.[ℂ] H, VacuumHamiltonian T a ω M)

include ha laws in
theorem heated_pos (nz : v ≠ 0) : 0 < ret T a v := by
  obtain ⟨ω,M,sa,nn,_,_,step,_⟩ := laws
  obtain ⟨sg,gen⟩ := heat_laws M sa nn
  have e : hot T a v = heatFlow M sa nn ((k a:ℝ)*a) v := by
    unfold hot k
    rw [← step,semigroup_block_power sg ha.le]
  have n : hot T a v ≠ 0 := by
    rw [e]
    intro h
    have inj := selfAdjoint_semigroup_injective sg M sa gen
      (show 0 ≤ (k a:ℝ)*a by positivity)
    exact nz (inj (h.trans (map_zero _).symm))
  unfold ret
  have pos := FirstPositive.heat_pos M sa nn (hot T a v) n a ha.le
  rwa [step] at pos

variable {J K L : Type*} [NormedAddCommGroup J] [InnerProductSpace ℝ J] [CompleteSpace J]
    [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]
    [NormedAddCommGroup L] [InnerProductSpace ℝ L] [CompleteSpace L]

include ha laws in
theorem absolute (input : Slab T v J K L a β s D) :
    0 ≤ D ∧ D ≤ (64*a+16*(a*√β*s))*returnAt T v (k a) := by
  by_cases ne : v ≠ 0
  · have b := bound T v ha laws input (heated_pos T v ha laws ne)
    exact ⟨b.1,b.2.2⟩
  have eq := not_ne_iff.mp ne
  subst v
  obtain ⟨_,p,f,P,rec,_,rfl⟩ := input
  have z : f = 0 := by
    have h := rec.mass
    simp only [mass,hot,map_zero,norm_zero,zero_pow (by decide : 2 ≠ 0)] at h
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp h)
  simp [z,returnAt]

include ha laws in
theorem ceiling (input : Slab T v J K L a β s D) (τ : ℝ) (short : a*β*s^2 ≤ τ) :
    D ≤ (64*a+16*√(a*τ))*returnAt T v (k a) := by
  apply (absolute _ _ ha laws input).2.trans
  obtain ⟨_,_,_,_,rec,_⟩ := input
  have c := short_clock ha rec.coupling short
  exact mul_le_mul_of_nonneg_right (by linarith only [c]) ((returns T v ha laws).pos _)

variable {ι : Type*} {l : Filter ι} {V : ι → Type*}
    [∀ i, NormedAddCommGroup (V i)] [∀ i, InnerProductSpace ℂ (V i)] [∀ i, CompleteSpace (V i)]
    (U : ∀ i, V i →L[ℂ] V i) (mesh coupling : ι → ℝ) (z : ∀ i, V i)
    (pos : ∀ i, 0 < mesh i) (az : Tendsto mesh l (𝓝 0))
    (phys : ∀ i, ∃ ω : V i, ∃ M : V i →ₗ.[ℂ] V i, VacuumHamiltonian (U i) (mesh i) ω M)
    {u w : ℝ} (hw : 0 < w) (one : Tendsto (sample U mesh z 1) l (𝓝 u))
    (two : Tendsto (sample U mesh z 2) l (𝓝 w))

def budget (a β s : ℝ) := a*√β*s

include pos az phys one two hw in
theorem necessary {δ R : ℝ} (gap : 16*R*u < δ*w) :
    ∀ᶠ i in l, ∀ {X Y Z : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
      [CompleteSpace X] [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
      [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [CompleteSpace Z] (s D : ℝ),
      Slab (U i) (z i) X Y Z (mesh i) (coupling i) s D →
      δ*mass (U i) (z i) (mesh i) ≤ D → R < budget (mesh i) (coupling i) s := by
  have q : Tendsto (fun i => (64*mesh i+16*R)*sample U mesh z 1 i) l (𝓝 (16*R*u)) := by
    simpa using (((az.const_mul 64).add_const (16*R)).mul one)
  have m := (live U mesh z pos az phys hw one two).1
  filter_upwards [q.eventually_lt (m.const_mul δ) gap] with i h
  intro X Y Z _ _ _ _ _ _ _ _ _ s D slab jump
  have e := (absolute _ _ (pos i) (phys i) slab).2
  by_contra! fail
  unfold budget at fail
  rw [sample,Nat.cast_one] at h
  have p := (returns (U i) (z i) (pos i) (phys i)).pos (k (mesh i))
  have f := e.trans (mul_le_mul_of_nonneg_right
    (show 64*mesh i+16*(mesh i*√(coupling i)*s) ≤ 64*mesh i+16*R by linarith only [fail]) p)
  exact (not_le_of_gt h) (jump.trans f)

#print axioms heated_pos
#print axioms absolute
#print axioms ceiling
#print axioms necessary
end LongClock

