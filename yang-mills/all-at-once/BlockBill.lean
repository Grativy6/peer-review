import TickReceipt
import AreaLaw
/-!
Add relative charges across a block of physical duration at least one.
A different direction, sparse set and family of masks is allowed at each tick.
-/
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

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (D : H →ₗ.[ℂ] H) (sa : IsSelfAdjoint D)
    (nn : ∀ u : D.domain, 0 ≤ (inner ℂ u.val (D u)).re)
local notation "S" => heatFlow D sa nn
variable (x : ℕ → H) (Ω : H) (unique : D.ker = ℂ ∙ Ω) (unit : ‖Ω‖ = 1) (inv : Ω ∈ D.ker)
    (total : closure (↑(Submodule.span ℂ (Set.range x)) : Set H) = ↑(ℂ ∙ Ω)ᗮ)
    (nz : ∀ i, x i ≠ 0)
local notation "F" => (fun i => LastSignal.score D sa nn (x i))

variable (z : ℕ → ∀ i, series i)
    (matchAt : ∀ j, ∃ b, Tendsto (see B (z j) 1) resolution (𝓝 b) ∧
      ∀ n, Tendsto (see B (z j) (2*(n+1))) resolution (𝓝 (raw D sa nn (x j) n)))




def after (i : ℕ × ℕ) (n s : ℕ) := (LongClock.trans B i ^ s) (chosen B z i n)

def bill (i : ℕ × ℕ) (j n l : ℕ) (d : ℕ → ℝ) :=
  ∀ s < l, Pays B i (after B z i j s) (after B z i n s) (d s)

theorem accumulated (i : ℕ × ℕ) (j n l : ℕ) (d : ℕ → ℝ) (cost : bill B z i j n l d) :
    area2 (after B z i j l) (after B z i n l) ≤
      exp (-(∑ s ∈ Finset.range l, d s))*startArea B z i j n := by
  induction l with
  | zero => simp [after,startArea]
  | succ l ih =>
    have before := ih (fun s hs => cost s (Nat.lt_succ_of_lt hs))
    have now := pays_exp B i _ _ (cost l (Nat.lt_succ_self l))
    have e (k) : after B z i k (l+1) = LongClock.trans B i (after B z i k l) := by
      rw [after,pow_succ',mul_apply_eq_comp];rfl
    rw [e,e,Finset.sum_range_succ,neg_add,Real.exp_add]
    exact now.trans ((mul_le_mul_of_nonneg_left before (exp_pos _).le).trans_eq (by ring))

def Earns (i : ℕ × ℕ) (j n : ℕ) (a : ℝ) :=
  0 < startArea B z i j n ∧ ∃ d : ℕ → ℝ,
    bill B z i j n (k (mesh A i)) d ∧ a ≤ ∑ s ∈ Finset.range (k (mesh A i)), d s

def Often (a : ℝ) :=
  ∃ᶠ j in atTop, ∃ᶠ n in atTop, j < n ∧ ∃ᶠ i in resolution, Earns B z i j n a

theorem at_site (i : ℕ × ℕ) (j n : ℕ) {a : ℝ} (pay : Earns B z i j n a) :
    shrunk B z i j n (exp (-a/2)) := by
  obtain ⟨pos,d,ok,sum⟩ := pay
  refine ⟨pos,?_⟩
  simp only [wait,one_mul,sq,← Real.exp_add,show -a/2+-a/2 = -a by ring]
  exact (accumulated B z i j n _ d ok).trans
    (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (neg_le_neg sum)) pos.le)

theorem repeated {a : ℝ} (many : Often B z a) : reads B z (exp (-a/2)) :=
  many.mono fun j hn => hn.mono fun n h => ⟨h.1,h.2.mono fun i v => at_site B z i j n v⟩

include unique unit inv total nz matchAt in
theorem enough {a : ℝ} (ha : 0 < a) (many : Often B z a) : Common B z :=
  first_answer B D sa nn x Ω unique unit inv total nz z matchAt (exp_pos _)
    (Real.exp_lt_one_iff.mpr (by linarith : -a/2 < 0)) (repeated B z many)

open YM.Joint YM.Reflection YM.Ordered YM.RealTime
variable (U : R4 → H ≃ₗᵢ[ℂ] H)
    (add : ∀ a b y, U (a+b) y = U a (U b y))
    (clockU : ∀ t y, U (timeVector t) y = flow D sa t y)
    (boost : Boosts U)

include unique unit inv total nz matchAt add clockU boost in
theorem paid_gap {a : ℝ} (ha : 0 < a) (many : Often B z a) :
    ContinuumSpectralConclusion D sa S Ω (a/4) ∧
      (∀ N, a/4 ≤ rate F N) ∧
      ∀ d : ℝ, 0 < d → d < a/2 → ∀ j n, ∀ᶠ i in resolution, can B z d i j n := by
  have u := lower_bound B D sa nn x Ω unique unit inv total nz z matchAt U add clockU boost
    (exp_pos _) (Real.exp_lt_one_iff.mpr (by linarith : -a/2 < 0)) (repeated B z many)
  rw [Real.log_exp,show -(-a/2)=a/2 by ring,show a/2/2=a/4 by ring] at u
  exact ⟨(exact_remaining D sa nn x Ω unit inv total nz (show 0<a/4 by positivity)).mpr u.1,u⟩

#print axioms accumulated
#print axioms at_site
#print axioms repeated
#print axioms enough
#print axioms paid_gap
end AllAtOnce
