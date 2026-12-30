import Recover
import OneDirection
/-! Credit to Room B for DirectedGrid, one_slice and area.
A plan fixes rotations and a relation, with no unknown mask functions. -/
open MeasureTheory ProbabilityTheory Filter YM.Blocking YM.OperatorForm YM.PhysicalTime
  YM.Wilson YM.Wilson.TorusProbe YM.Marginal YM.Flux YM.Variational135
  Refresh TurnBack AllAtOnce OrchardDirection
open scoped ProbabilityTheory InnerProductSpace ComplexOrder Topology Classical
noncomputable section
namespace Pool
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 500000
open SecondVoice StandingRoom BothTurns LastSignal LongClock YM.Mosco
attribute [local instance] LongClock.full
variable {u : ℕ → ℝ} {A : ℝ} (B : Family u A)

structure Plan (i : ℕ × ℕ) (β : ℝ) where
  even : evenSite i
  rot : Edge i → SU 2
  small : ∀ j, Size (defining 2) (rot j) (radius β)
  block : Edge i → Edge i → Prop
  cover : ∀ j k, j ≠ k → color even j = color even k → block j k ∨ block k j

variable {i : ℕ × ℕ} {β : ℝ}

def Plan.turns (p : Plan i β) (j : Edge i) : Set (Config i) :=
  {w | ∃ k, p.block j k ∧ w = AllAtOnce.turn k (p.rot k)}

def Plan.full (p : Plan i β) :=
  ∀ j k, j ≠ k → color p.even j = color p.even k → p.block j k

def Plan.put (p : Plan i β) (f : Edge i → Config i → ℝ)
    (hf : ∀ j, Good (p.turns j) (f j)) : DirectedGrid i β where
  even := p.even
  rot := p.rot
  small := p.small
  mask := f
  cont := fun j => (hf j).1
  bd := fun j => (hf j).2.1
  arrow := by
    intro j k ne same
    rcases p.cover j k ne same with t|t
    · exact .inr ((hf j).2.2 _ ⟨k,t,rfl⟩)
    · exact .inl ((hf k).2.2 _ ⟨j,t,rfl⟩)

def Plan.putFull (p : Plan i β) (all : p.full) (f : Edge i → Config i → ℝ)
    (hf : ∀ j, Good (p.turns j) (f j)) : Grid i β where
  even := p.even
  rot := p.rot
  size := p.small
  mask := f
  cont := fun j => (hf j).1
  bd := fun j => (hf j).2.1
  localMask := fun j k ne same => (hf k).2.2 _ ⟨j,all k j ne.symm same.symm,rfl⟩

def fromGrid (p : Grid i β) : Plan i β :=
  ⟨p.even,p.rot,p.size,(fun j k => j ≠ k ∧ color p.even j = color p.even k),
   fun _ _ ne same => Or.inl ⟨ne,same⟩⟩

def fromDirected (p : DirectedGrid i β) : Plan i β :=
  ⟨p.even,p.rot,p.small,(fun j k => ∀ x, p.mask j (AllAtOnce.turn k (p.rot k)*x) = p.mask j x),
    fun j k ne same => (p.arrow j k ne same).symm⟩

def strength (i : ℕ × ℕ) (p : Plan i (beta u i)) (F : C(Config i,ℂ)) :=
  ∑ j : Edge i, visible (BothTurns.law i) (wave B i)
    (AllAtOnce.turn j (p.rot j)) (p.turns j) F

theorem full_upper (p : Grid i (beta u i)) (F : C(Config i,ℂ)) :
    combined B i p F ≤ strength B i (fromGrid p) F := by
  apply Finset.sum_le_sum
  intro j _
  apply bounds _ _ _ (s:=(fromGrid p).turns j) _ F
  refine ⟨p.cont j,p.bd j,?_⟩
  rintro _ ⟨k,⟨ne,same⟩,rfl⟩
  exact p.localMask k j ne.symm same.symm

theorem directed_upper (p : DirectedGrid i (beta u i)) (F : C(Config i,ℂ)) :
    pooled B i p F ≤ strength B i (fromDirected p) F := by
  apply Finset.sum_le_sum
  intro j _
  apply bounds _ _ _ (s:=(fromDirected p).turns j) _ F
  refine ⟨p.cont j,p.bd j,?_⟩
  rintro _ ⟨k,ok,rfl⟩
  exact ok

theorem select_masks (p : Plan i (beta u i)) (F : C(Config i,ℂ))
    {r : ℝ} (h0 : 0 ≤ r) (hr : r < 1) :
    ∃ f, ∃ hf : ∀ j, Good (p.turns j) (f j),
      r^2 * strength B i p F ≤ 2 * pooled B i (p.put f hf) F := by
  choose f hf h using (fun j => recover (BothTurns.law i) (wave B i)
    (AllAtOnce.turn j (p.rot j)) (p.turns j) F h0 hr)
  refine ⟨f,hf,?_⟩
  unfold strength pooled
  rw [Finset.mul_sum,Finset.mul_sum]
  exact Finset.sum_le_sum fun j _ => h j

theorem area_from_plan (x y v : series i)
    (mem : v ∈ Submodule.span ℂ ({wait B i 1 x,wait B i 1 y}: Set (series i)))
    (nz : v ≠ 0) (p : Plan i (beta u i)) {F : C(Config i,ℂ)} (id : Represents B i v F)
    {r : ℝ} (h0 : 0 ≤ r) (hr : r < 1) :
    area2 (wait B i 1 x) (wait B i 1 y) ≤
      Real.exp (-(k (mesh A i):ℝ)*(r^2 * strength B i p F/(8*AllAtOnce.price*‖v‖^2)))*area2 x y := by
  obtain ⟨f,hf,h⟩ := select_masks B p F h0 hr
  apply (OrchardDirection.area B i x y v mem nz (p.put f hf) id).trans
  apply mul_le_mul_of_nonneg_right _ (area_nn _ _)
  apply Real.exp_le_exp.mpr
  apply mul_le_mul_of_nonpos_left _ (neg_nonpos.mpr (by positivity))
  have hp := price_pos
  have hv := norm_pos_iff.mpr nz
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right h (show 0 ≤ 4*AllAtOnce.price*‖v‖^2 by positivity)]

#print axioms full_upper
#print axioms directed_upper
#print axioms select_masks
#print axioms area_from_plan
end Pool
