import FourColors
import BlockBill
/-! Partition the actual spatial torus into four sparse sets. This
costs a factor of four even for an observable extending over the box. -/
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



def evenSite (i : ℕ × ℕ) := 2 ∣ YM.Variational135.side (cell i)

theorem eventually_even : ∀ᶠ i in resolution, evenSite i := by
  apply (nested _).mpr
  filter_upwards [eventually_gt_atTop 0] with n hn
  exact Eventually.of_forall fun v =>
    dvd_mul_of_dvd_right (dvd_pow_self 2 hn.ne') (v+2)

structure Grid (i : ℕ × ℕ) (β : ℝ) where
  even : evenSite i
  rot : Edge i → SU 2
  size : ∀ j, Size π₂ (rot j) (radius β)
  mask : Edge i → (Config i → ℝ)
  cont : ∀ j, Continuous (mask j)
  bd : ∀ j x, |mask j x| ≤ 1
  localMask : ∀ j k, j ≠ k → color even j = color even k → ∀ x,
    mask k (turn j (rot j)*x) = mask k x

def Grid.part {i : ℕ × ℕ} {β : ℝ} (p : Grid i β) (a : Color) : Panel i β where
  links := {j | color p.even j = a}
  sparse := four p.even a
  rot := fun j => p.rot j.val
  size := fun j => p.size j.val
  mask := fun j => p.mask j.val
  valid := ⟨fun j => p.cont j.val,fun j => p.bd j.val,fun j k ne =>
    p.localMask _ _ (fun h => ne (Subtype.ext h)) (j.property.trans k.property.symm)⟩

def combined (i : ℕ × ℕ) (p : Grid i (beta u i)) (F : C(Config i,ℂ)) :=
  ∑ j : Edge i, signal (BothTurns.law i) (wave B i) (p.mask j) (turn j (p.rot j)) F

theorem split_total (i : ℕ × ℕ) (p : Grid i (beta u i)) (F : C(Config i,ℂ)) :
    (∑ c, total B i (p.part c) F) = combined B i p F := by
  let f := fun j => signal (BothTurns.law i) (wave B i) (p.mask j) (turn j (p.rot j)) F
  change _ = ∑ j, f j
  rw [← Fintype.sum_fiberwise (color p.even) f]
  apply Finset.sum_congr rfl
  intro c _
  unfold total
  refine @Fintype.sum_equiv _ _ ℝ _ _ _ ?_ _ _ ?_
  · exact Equiv.refl _
  · intro; rfl

theorem select_color (i : ℕ × ℕ) (p : Grid i (beta u i)) (F : C(Config i,ℂ)) :
    ∃ c : Color, combined B i p F ≤ 4 * total B i (p.part c) F := by
  obtain ⟨c,_,best⟩ := Finset.univ.exists_max_image (fun c => total B i (p.part c) F)
    Finset.univ_nonempty
  refine ⟨c,?_⟩
  rw [← split_total]
  apply (Finset.sum_le_sum best).trans
  rw [Finset.sum_const,Finset.card_univ,count,nsmul_eq_mul,Nat.cast_ofNat]

theorem whole_slice (i : ℕ × ℕ) (p : Grid i (beta u i)) {v : series i} {F : C(Config i,ℂ)}
    (id : Represents B i v F) :
    combined B i p F ≤ 4*AllAtOnce.price * (‖v‖^2 - ‖LongClock.trans B i v‖^2) := by
  obtain ⟨c,le⟩ := select_color B i p F
  rw [mul_assoc]
  exact le.trans (mul_le_mul_of_nonneg_left (measure B i _ id) (by norm_num))

theorem all_pay (i : ℕ × ℕ) (x y v : series i) (mem : v ∈ Submodule.span ℂ ({x,y}: Set (series i)))
    (nz : v ≠ 0) (p : Grid i (beta u i)) {F : C(Config i,ℂ)} (id : Represents B i v F)
    {d : ℝ} (bd : 4*d*AllAtOnce.price*‖v‖^2 ≤ combined B i p F) :
    Pays B i x y d := by
  obtain ⟨c,le⟩ := select_color B i p F
  exact .inr ⟨v,mem,nz,F,p.part c,id,by linarith only [bd,le]⟩

#print axioms eventually_even
#print axioms split_total
#print axioms select_color
#print axioms whole_slice
#print axioms all_pay
end AllAtOnce
