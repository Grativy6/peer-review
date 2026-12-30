import Trajectory
/-! The same coefficients follow the pair for all offsets. A fixed absolute floor would fail. -/
open MeasureTheory ProbabilityTheory Filter YM.Blocking YM.OperatorForm YM.PhysicalTime
  YM.Wilson YM.Wilson.TorusProbe YM.Marginal YM.Flux YM.Variational135
  Refresh TurnBack AllAtOnce OrchardDirection
open scoped ProbabilityTheory InnerProductSpace ComplexOrder Topology Classical
noncomputable section
open Pool RareResponse
open SiteFloor
namespace AfterStep
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 500000
open SecondVoice StandingRoom BothTurns LastSignal LongClock YM.Mosco
attribute [local instance] LongClock.full
variable {u : ℕ → ℝ} {A : ℝ} (B : Family u A)
variable {i : ℕ × ℕ}
local notation "π₂" => defining 2
local notation "ν" => BothTurns.law i

open AfterStep
def Reads (i : ℕ × ℕ) (v : series i) (a : ℕ) (J : ℕ → ℝ) :=
  ∀ t, ∃ (ψ : C(Config i,ℂ)) (p : Plan i (beta u i)),
    p.full ∧ Represents B i (((stride B i a)^t) v) ψ ∧ J t = RareResponse.reading B i p ψ

theorem one_mixture {m M : ℝ} {n : ℕ} (par : Parameters B i m M n)
    (ev : evenSite i) (z : ℕ → ∀ i, series i) {j l : ℕ}
    (pos : 0 < startArea B z i j l) :
    ∃ v ∈ Submodule.span ℂ ({wait B i 1 (chosen B z i j),wait B i 1 (chosen B z i l)} : Set (series i)),
    v ≠ 0 ∧ inner ℂ (vac B i) v = 0 ∧ ∀ a : ℕ, ∃ J, Reads B i v a J ∧
      ∀ t s : ℕ, fractionAt i m M n *
        (‖stride B i a v‖^2 / ‖v‖^2)^s * ‖(stride B i a ^ t) v‖^2 ≤ J (t+s) := by
  obtain ⟨v,mem,nz,h,F,id⟩ := centered_endpoint B (x:=chosen B z i j) (y:=chosen B z i l) pos
  exact ⟨v,mem,nz,h,fun a => window_score B ev par nz h id a⟩

theorem all_times (i : ℕ × ℕ) (ev : evenSite i) :
    ∃ b > (0:ℝ), ∀ (z : ℕ → ∀ i, series i) (j l : ℕ), 0 < startArea B z i j l →
    ∃ v ∈ Submodule.span ℂ ({wait B i 1 (chosen B z i j),wait B i 1 (chosen B z i l)} : Set (series i)),
    v ≠ 0 ∧ inner ℂ (vac B i) v = 0 ∧ ∀ a : ℕ, ∃ J, Reads B i v a J ∧
      ∀ t s : ℕ, b * (‖stride B i a v‖^2 / ‖v‖^2)^s * ‖(stride B i a ^ t) v‖^2 ≤ J (t+s) := by
  obtain ⟨m,M,n,par⟩ := parameters B i
  have mp := par.1
  have hp := mp.trans_le ((par.2.1 1).trans (par.2.2.1 1))
  exact ⟨_,SiteFloor.positive (i:=i) mp hp par.2.2.2.1,fun z _ _ pos => one_mixture B par ev z pos⟩

theorem absolute {v : series i} {J : ℕ → ℝ} (read : Reads B i v 1 J) :
    Tendsto J atTop (𝓝 0) := by
  have nn (t) : 0 ≤ J t := by
    obtain ⟨F,p,_,_,eq⟩ := read t
    rw [eq]
    exact le_trans (Finset.sum_nonneg fun _ _ => add_nonneg (sq_nonneg _) (sq_nonneg _))
      (improves B p F)
  let T := LongClock.trans B i
  let r := lengthSq T v
  have step (t : ℕ) : r (t+1) = ‖T ((T^t) v)‖^2 := by
    unfold r lengthSq; rw [pow_succ' T t,mul_apply_eq_comp]
  have anti : Antitone r := by
    apply antitone_nat_of_succ_le
    intro t
    rw [step]
    exact pow_le_pow_left₀ (norm_nonneg _) ((ProbeBridge.symm_norm _ _ _
      (B.spacing_pos (cell i)) (B.physical (cell i))).2 _) 2
  have below : BddBelow (Set.range r) := ⟨0,by rintro _ ⟨t,rfl⟩; exact sq_nonneg _⟩
  have lim := tendsto_atTop_ciInf anti below
  have hi : Tendsto (fun t => 4*AllAtOnce.price*(r t-r (t+1))) atTop (𝓝 0) := by
    simpa only [Function.comp_def,sub_self,mul_zero] using
      (lim.sub (lim.comp (tendsto_add_atTop_nat 1))).const_mul (4*AllAtOnce.price)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hi nn
  intro t
  obtain ⟨F,p,_,id,eq⟩ := read t
  rw [eq]
  simp only [stride,pow_one] at id
  change _ ≤ 4*AllAtOnce.price*(r t-r (t+1))
  rw [step]
  exact RareResponse.bounded B p id

#print axioms one_mixture
#print axioms all_times
#print axioms absolute
end AfterStep
