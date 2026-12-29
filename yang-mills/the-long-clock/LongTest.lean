import SlabSpeed
/-!
The test is on the signal heated by k = ceil (1/a). The motion D
is a squared displacement in a common stationary flight. The
normalization used in the estimate is the heated norm, not the
possibly divergent zero-time norm.
-/
open Set Filter Refresh Real YM.Wilson YM.PhysicalTime TurnBack
open scoped Topology InnerProductSpace
noncomputable section
namespace LongClock

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (T : H →L[ℂ] H) (z : H)

def mass (a : ℝ) := ‖hot T a z‖^2

def Slab (J K L : Type*) [NormedAddCommGroup J] [InnerProductSpace ℝ J] [CompleteSpace J]
    [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]
    [NormedAddCommGroup L] [InnerProductSpace ℝ L] [CompleteSpace L]
    (a β s D : ℝ) : Prop :=
  0 ≤ s ∧ ∃ (p : PairScale.Probe J K) (f : J)
    (P : ℕ → Flight (avg p.observable) (avg p.gradient) L s),
    Record (mass T z a) (ret T a z) (‖T (hot T a z)‖^2) β p f ∧
    Joint (returnAt T (hot T a z)) f P (width β s) ∧
    D = ‖(P 0).y f-(P 0).x f‖^2

variable [CompleteSpace H] {a : ℝ} (ha : 0 < a)
    (phys : ∃ ω : H, ∃ D : H →ₗ.[ℂ] H, VacuumHamiltonian T a ω D)

include ha phys in
theorem hot_mass : mass T z a = returnAt T z (2*k a) := by
  obtain ⟨ω,Ham,hp⟩ := phys
  exact (twice _ _ (ProbeBridge.symm_norm T Ham ω ha hp).1 (k a)).symm

include ha phys in
theorem bound {J K L : Type*} [NormedAddCommGroup J] [InnerProductSpace ℝ J] [CompleteSpace J]
    [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]
    [NormedAddCommGroup L] [InnerProductSpace ℝ L] [CompleteSpace L]
    {β s D : ℝ} (input : Slab T z J K L a β s D) (hr : 0 < ret T a z) :
    0 ≤ D ∧ D ≤ (64+16*√β*s)*(mass T z a-ret T a z) ∧
    D ≤ (64*a+16*(a*√β*s))*returnAt T z (k a) := by
  obtain ⟨hs,p,f,P,h,j,rfl⟩ := input
  have zero : returnAt T (hot T a z) 0 = mass T z a := by
    rw [returnAt,pow_zero,one_apply_eq_self]
    exact (norm_sq_eq_re_inner (𝕜:=ℂ) (hot T a z)).symm
  have one : returnAt T (hot T a z) 1 = ret T a z := by rw [returnAt,pow_one];rfl
  have b := speed h hr (returns T _ ha phys) zero one P hs j
  refine ⟨sq_nonneg _,b,b.trans ?_⟩
  exact (mul_le_mul_of_nonneg_left (late_loss T z ha phys)
    (show 0 ≤ 64+16*√β*s by positivity)).trans_eq (by ring)

theorem to_cap {β s D δ m M : ℝ} (hs : 0 ≤ s)
    (n : 0 ≤ M) {r : ℝ} (bound : D ≤ (64+16*√β*s)*(M-r))
    (moved : δ*M ≤ D) (size : m*(64*a+16*(a*√β*s)) ≤ δ) :
    r ≤ exp (-m*a)*M := by
  have p : 0 < 64+16*√β*s := by positivity
  have h := mul_le_mul_of_nonneg_right size n
  have u : r ≤ (-m*a+1)*M := by
    apply le_of_mul_le_mul_left _ p
    linarith only [bound,moved,h]
  exact u.trans (mul_le_mul_of_nonneg_right (add_one_le_exp _) n)

variable {ι : Type*} {l : Filter ι} {V : ι → Type*}
    [∀ i, NormedAddCommGroup (V i)] [∀ i, InnerProductSpace ℂ (V i)] [∀ i, CompleteSpace (V i)]
    (U : ∀ i, V i →L[ℂ] V i) (a : ι → ℝ) (v : ∀ i, V i)
    (pos : ∀ i, 0 < a i) (az : Tendsto a l (𝓝 0))
    (laws : ∀ i, ∃ ω : V i, ∃ H : V i →ₗ.[ℂ] V i, VacuumHamiltonian (U i) (a i) ω H)

def sample (j : ℕ) (i : ι) := returnAt (U i) (v i) ⌈(j:ℝ)/a i⌉₊

include pos az laws
theorem rounded {w b : ℝ} (one : Tendsto (sample U a v 1) l (𝓝 b))
    (j : ℕ) (hj : 2 ≤ j) (obs : Tendsto (sample U a v j) l (𝓝 w)) :
    Tendsto (fun i => returnAt (U i) (v i) (j*k (a i))) l (𝓝 w) := by
  have f : Tendsto (fun i => returnAt (U i) (v i) (k (a i))) l (𝓝 b) := by
    apply one.congr
    intro i
    rw [sample,Nat.cast_one]
    rfl
  have high := (az.mul f).const_mul (j:ℝ)
  rw [zero_mul,mul_zero] at high
  have err : Tendsto (fun i => sample U a v j i - returnAt (U i) (v i) (j*k (a i)))
      l (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds high
      (fun i => (round_error (returns _ _ (pos i) (laws i)) (pos i) j hj).1)
      (fun i => (round_error (returns _ _ (pos i) (laws i)) (pos i) j hj).2)
  simpa only [sub_zero,sub_sub_cancel] using obs.sub err

theorem live {w b : ℝ} (hw : 0 < w) (one : Tendsto (sample U a v 1) l (𝓝 b))
    (two : Tendsto (sample U a v 2) l (𝓝 w)) :
    Tendsto (fun i => mass (U i) (v i) (a i)) l (𝓝 w) ∧
    ∀ᶠ i in l, 0 < ret (U i) (a i) (v i) := by
  have t : Tendsto (fun i => mass (U i) (v i) (a i)) l (𝓝 w) := by
    apply (rounded U a v pos az laws one 2 le_rfl two).congr
    intro i
    exact (hot_mass _ _ (pos i) (laws i)).symm
  have f : Tendsto (fun i => returnAt (U i) (v i) (k (a i))) l (𝓝 b) := by
    apply one.congr
    intro i
    rw [sample,Nat.cast_one]
    rfl
  have small := az.mul f
  rw [zero_mul] at small
  refine ⟨t,?_⟩
  filter_upwards [small.eventually_lt t hw] with i h
  have d := late_loss (U i) (v i) (pos i) (laws i)
  unfold mass at h
  linarith only [d,h]

#print axioms hot_mass
#print axioms bound
#print axioms to_cap
#print axioms rounded
#print axioms live
end LongClock

