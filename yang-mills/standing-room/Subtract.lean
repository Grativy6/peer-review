import OneSpeck
/-! The stationary component is one scalar in a diagonal return.
Subtract it before applying the score normalization. -/
open MeasureTheory ProbabilityTheory Filter YM.Blocking YM.OperatorForm YM.PhysicalTime
  YM.Wilson YM.Wilson.TorusProbe YM.Marginal YM.Flux YM.Variational135
  Refresh TurnBack
open scoped ProbabilityTheory InnerProductSpace ComplexOrder Topology
noncomputable section
namespace StandingRoom
set_option maxHeartbeats 5500000
set_option synthInstance.maxHeartbeats 490000
local notation "μ₂" => suHaar 2
local notation "π₂" => defining 2
local notation "hπ₂" => MatrixFamily.rep_continuous (definingFamily 2)

open BothTurns LongClock LastSignal YM.Mosco
open Real (exp exp_pos)
attribute [local instance] LongClock.full
variable {u : ℕ → ℝ} {A : ℝ} (B : Family u A)
variable (z : ℕ → ∀ i, series i)

def remove (i : ℕ × ℕ) (v : series i) :=
  v - (inner ℂ (vac B i) v) • vac B i

theorem norm_vac (i : ℕ × ℕ) : inner ℂ (vac B i) (vac B i) = 1 := by
  rw [inner_self_eq_norm_sq_to_K,show ‖vac B i‖ = 1 from B.un _]
  simp

theorem centered (i : ℕ × ℕ) (v : series i) : inner ℂ (vac B i) (remove B i v) = 0 := by
  rw [remove,inner_sub_right,inner_smul_right,norm_vac,mul_one,sub_self]

theorem decompose (i : ℕ × ℕ) (v : series i) (ctr : inner ℂ (vac B i) v = 0)
    (a : ℂ) (k : ℕ) :
    returnAt (LongClock.trans B i) (v+a • vac B i) k =
      returnAt (LongClock.trans B i) v k + ‖a‖^2 := by
  have rev : inner ℂ v (vac B i) = 0 := by rw [← inner_conj_symm,ctr];simp
  rw [returnAt,returnAt,map_add,map_smul,stay,inner_add_left,inner_add_right,
    inner_smul_right,rev,mul_zero,add_zero,inner_smul_left,inner_add_right,
    persistent,ctr,inner_smul_right,norm_vac,zero_add,mul_one,
    mul_comm (starRingEnd ℂ a) a,Complex.mul_conj,Complex.add_re,Complex.ofReal_re,
    Complex.normSq_eq_norm_sq]

theorem repair (i : ℕ × ℕ) (v : series i) (k : ℕ) :
    returnAt (LongClock.trans B i) (remove B i v) k =
      returnAt (LongClock.trans B i) v k - ‖inner ℂ (vac B i) v‖^2 := by
  have h := decompose B i _ (centered B i v) (inner ℂ (vac B i) v) k
  rw [show remove B i v + inner ℂ (vac B i) v • vac B i = v from sub_add_cancel _ _] at h
  exact eq_sub_of_add_eq h.symm

/-- Perturb only label zero, by exactly one mesh unit in norm. -/
def speckled (j : ℕ) (i : ℕ × ℕ) :=
  if j=0 then z 0 i + (mesh A i : ℂ) • vac B i else z j i

theorem dist_zero (i : ℕ × ℕ) : ‖speckled B z 0 i - z 0 i‖ = mesh A i := by
  simp only [speckled,ite_true,add_sub_cancel_left,norm_smul,show ‖vac B i‖=1 from B.un _,
    mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (show 0 < mesh A i from B.spacing_pos _)]

variable (clean : ∀ i, inner ℂ (vac B i) (z 0 i) = 0)
include clean
theorem restores (i : ℕ × ℕ) :
    remove B i (speckled B z 0 i) = z 0 i := by
  simp only [speckled,ite_true,remove,inner_add_right,clean,inner_smul_right,
    norm_vac,mul_one,zero_add,add_sub_cancel_right]

theorem loses_forever (i : ℕ × ℕ) {m : ℝ} (hm : 0 < m) :
    ∀ᶠ n in atTop, ¬ Here B (speckled B z) i n m := by
  apply speck B (speckled B z) i 0 _ hm
  simp only [speckled,ite_true,inner_add_right,clean,inner_smul_right,
    norm_vac,mul_one,zero_add]
  exact Complex.ofReal_ne_zero.mpr (B.spacing_pos _).ne'

theorem same_limits (j n : ℕ) {a : ℝ} (matchTime : Tendsto (see B (z j) n) resolution (𝓝 a)) :
    Tendsto (see B (speckled B z j) n) resolution (𝓝 a) := by
  by_cases h : j = 0
  · subst j
    have t : Tendsto (fun i => mesh A i ^ 2) resolution (𝓝 0) := by
      simpa using (mesh_zero A).pow 2
    have b := matchTime.add t
    rw [add_zero] at b
    apply b.congr
    intro i
    simp only [see,sample,speckled,ite_true,decompose B i (z 0 i) (clean i),
      Complex.norm_real,Real.norm_eq_abs,sq_abs]
  · rw [show speckled B z j = z j by funext i; simp only [speckled,ite_eq_right h]]
    exact matchTime

#print axioms norm_vac
#print axioms centered
#print axioms decompose
#print axioms repair
#print axioms dist_zero
#print axioms restores
#print axioms loses_forever
#print axioms same_limits
end StandingRoom
