import PositiveMask
import Subtract
/-! Embed a single nontrivial measurement in a full admissible grid.
The witness may vary with the field. -/
open MeasureTheory ProbabilityTheory Filter YM.Blocking YM.OperatorForm YM.PhysicalTime
  YM.Wilson YM.Wilson.TorusProbe YM.Marginal YM.Flux YM.Variational135
  Refresh TurnBack
open scoped ProbabilityTheory InnerProductSpace ComplexOrder Topology Classical
noncomputable section
namespace AllAtOnce
set_option maxHeartbeats 5500000
set_option synthInstance.maxHeartbeats 490000
local notation "μ₂" => suHaar 2
local notation "π₂" => defining 2
local notation "hπ₂" => MatrixFamily.rep_continuous (definingFamily 2)

open SecondVoice StandingRoom BothTurns LastSignal LongClock YM.Mosco
open Real (exp exp_pos log)
attribute [local instance] LongClock.full
variable {u : ℕ → ℝ} {A : ℝ} (B : Family u A)



theorem idle {i : ℕ × ℕ} (j : Edge i) : turn j (1 : SU 2) = 1 := by
  funext l
  by_cases e : l=j
  · simp [turn,e]
  simp [turn,e]

theorem detects (i : ℕ × ℕ) (ev : evenSite i)
    (F : C(Config i,ℂ)) (nc : ∃ x y, F x ≠ F y) :
    ∃ p : Grid i (beta u i), 0 < combined B i p F := by
  let : ConnectedSpace (SU 2) := YM.Spin130.connected
  obtain ⟨j,g,b,ok,en,h⟩ := obtain_link π₂ hπ₂ F nc
    (radius_exact (B.coupling_pos (cell i))).1
  have sz := (ok j).2
  rw [Function.update_self] at sz
  have t : b j ≤ radius (beta u i) := by
    apply le_of_sq_le_sq _ (radius_exact (B.coupling_pos (cell i))).1.le
    rw [← en]
    exact Finset.single_le_sum (f:=fun l => (b l)^2) (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
  obtain ⟨φ,c,bd,pos⟩ := one_mask (BothTurns.law i) (wave B i) (B.d (cell i)).pos F (turn j g) h
  let rot := fun l : Edge i => if l = j then g else 1
  let mask := fun (l : Edge i) => if l = j then φ else fun _ => 0
  have size (l) : Size π₂ (rot l) (radius (beta u i)) := by
    by_cases e : l=j
    · subst l
      simp only [rot,ite_true]
      exact fun x => (sz x).trans (mul_le_mul_of_nonneg_right t (norm_nonneg x))
    simp only [rot,ite_eq_right e]
    intro x
    rw [map_one]
    change ‖x-x‖ ≤ _
    rw [sub_self,norm_zero]
    exact mul_nonneg (radius_exact (B.coupling_pos (cell i))).1.le (norm_nonneg x)
  have cont (l) : Continuous (mask l) := by unfold mask;split;exact c;exact continuous_const
  have un (l x) : |mask l x| ≤ 1 := by unfold mask; split;exact bd x;norm_num
  have localM (l m) (ne : l ≠ m) (x) : mask m (turn l (rot l)*x) = mask m x := by
    by_cases e : m=j
    · subst m
      simp only [rot,ite_eq_right ne,idle,one_mul]
    simp only [mask,ite_eq_right e]
  let p : Grid i (beta u i) := ⟨ev,rot,size,mask,cont,un,fun l m ne _ => localM l m ne⟩
  refine ⟨p,?_⟩
  let f := fun l => signal (BothTurns.law i) (wave B i) (mask l) (turn l (rot l)) F
  have low : 0 < f j := by simpa only [f,mask,rot,ite_true] using pos
  exact low.trans_le (Finset.single_le_sum (f:=f)
    (fun _ _ => add_nonneg (sq_nonneg _) (sq_nonneg _)) (Finset.mem_univ j))

theorem survives (i : ℕ × ℕ) (v : series i) (h : v ∉ ℂ ∙ vac B i) :
    wait B i 1 v ∉ ℂ ∙ vac B i := by
  intro hyp
  obtain ⟨a,e⟩ := Submodule.mem_span_singleton.mp hyp
  have t : wait B i 1 (a • vac B i) = wait B i 1 v := by
    rw [map_smul,wait,stay]
    exact e
  obtain ⟨sa,nn,_,_,eq,_⟩ := B.physical (cell i)
  obtain ⟨sg,gen⟩ := heat_laws _ sa nn
  have ha := B.spacing_pos (cell i)
  unfold wait LongClock.trans at t
  rw [← eq,semigroup_block_power sg ha.le] at t
  exact h (Submodule.mem_span_singleton.mpr
    ⟨a,selfAdjoint_semigroup_injective sg _ sa gen
      (mul_nonneg (Nat.cast_nonneg _) ha.le) t⟩)

theorem active (i : ℕ × ℕ) (v : series i) (h : v ∉ ℂ ∙ vac B i) :
    ∃ F : C(Config i,ℂ), Represents B i (wait B i 1 v) F ∧ ∃ x y, F x ≠ F y := by
  have kpos : 0 < k (mesh A i) := Nat.ceil_pos.mpr (one_div_pos.mpr (B.spacing_pos _))
  obtain ⟨s,hs⟩ := Nat.exists_eq_succ_of_ne_zero kpos.ne'
  have r : ∃ F, Represents B i (wait B i 1 v) F := by
    rw [wait,one_mul,hs,pow_succ',mul_apply_eq_comp]
    exact BothTurns.realize μ₂ π₂ hπ₂ (B.d (cell i)) (LongClock.trans B i)
      (B.step (cell i)) _
  obtain ⟨F,id⟩ := r
  refine ⟨F,id,?_⟩
  by_contra! flat
  let c := F 1
  have e : wave B i * F = c • wave B i := by
    ext y
    rw [ContinuousMap.mul_apply,ContinuousMap.smul_apply,smul_eq_mul,flat y 1,mul_comm]
  apply survives B i v h
  refine Submodule.mem_span_singleton.mpr ⟨c,?_⟩
  apply Subtype.ext
  unfold Represents at id
  rw [id,e,map_smul,Submodule.coe_smul_of_tower,vac,B.vac]

#print axioms idle
#print axioms detects
#print axioms survives
#print axioms active
end AllAtOnce
