import Unseen
/-! A sufficient test involving one spatial turn of one combination
per group. Same Wilson law, turn budget and observable as Both Turns. -/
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

open BothTurns LastSignal LongClock YM.Mosco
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
local notation "F" => (fun i => score D sa nn (x i))

variable (z : ℕ → ∀ i, series i)
    (matchAt : ∀ j, ∃ b, Tendsto (see B (z j) 1) resolution (𝓝 b) ∧
      ∀ n, Tendsto (see B (z j) (2*(n+1))) resolution (𝓝 (raw D sa nn (x j) n)))


def Represents (i : ℕ × ℕ) (v : series i) (psi : C(Config i,ℂ)) :=
  v.val = ContinuousMap.toLp 2 (law i) ℂ (wave B i * psi)

theorem realize_all (i : ℕ × ℕ) (s : Finset ℕ)
    (v : series i) (hv : v ∈ combinations B z i s) : ∃ psi, Represents B i v psi := by
  unfold combinations at hv
  induction hv using Submodule.span_induction with
  | mem v ok =>
    obtain ⟨j,rfl⟩ := ok
    exact ⟨_,profile_eq B z i j.val⟩
  | zero =>
    refine ⟨0,?_⟩
    rw [Represents,mul_zero,map_zero]
    rfl
  | add v w _ _ ih ig =>
    obtain ⟨psi,hF⟩ := ih
    obtain ⟨G,hG⟩ := ig
    refine ⟨psi+G,?_⟩
    unfold Represents at *
    rw [mul_add,map_add,← hF,← hG]
    rfl
  | smul a v _ ih =>
    obtain ⟨psi,hF⟩ := ih
    refine ⟨a • psi,?_⟩
    unfold Represents at *
    rw [mul_smul_comm,map_smul,← hF]
    rfl

theorem combo_bound (i : ℕ × ℕ) {v : series i} {psi : C(Config i,ℂ)} (id : Represents B i v psi)
    (e : Edge i) (g : SU 2) (ok : Size π₂ g (radius (beta u i))) :
    mean (law i) (wave B i) psi (liftEdge e g)^2 ≤ (1+exp 1)^2 * cost B i v := by
  let t := radius (beta u i)
  obtain ⟨ht,p⟩ := radius_exact (B.coupling_pos (cell i))
  have small : Allows π₂ (liftEdge e g) (single e t) := by
    intro f
    by_cases h : f = e
    · subst f
      simp only [single,liftEdge,ite_true,Function.update_self]
      exact ⟨ht.le,ok⟩
    · simp [single,liftEdge,h,Size]
  have eq : beta u i * (energy (single e t) + faces (single e t)/2) = 1 := by
    rw [single_energy,single_faces (side_ge (cell i))]
    change 3*beta u i*t^2 = 1 at p
    linarith only [p]
  obtain ⟨a,y⟩ := one_slice_at μ₂ π₂ hπ₂ (B.coupling_pos (cell i)) (B.d (cell i)) _
    (B.step (cell i)) v psi id small eq.le
  rw [cost_eq]
  exact a.trans ((mul_le_mul_of_nonneg_right y (by positivity)).trans_eq (by ring))

def Rings (i : ℕ × ℕ) (s : Finset ℕ) (d : ℝ) :=
  ∃ v ∈ combinations B z i s, 0 < ‖v‖ ∧ ∃ psi, Represents B i v psi ∧
    ∃ (e : Edge i) (g : SU 2), Size π₂ g (radius (beta u i)) ∧
      d*mesh A i*‖v‖^2 ≤ mean (law i) (wave B i) psi (liftEdge e g)^2

theorem rings_to_mobile (i : ℕ × ℕ) {s : Finset ℕ} {d : ℝ} (rings : Rings B z i s d) :
    Mobile B z i s (d/(1+exp 1)^2) := by
  obtain ⟨v,mem,pos,psi,id,e,g,ok,good⟩ := rings
  refine ⟨v,mem,pos,?_⟩
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,div_le_iff₀ (by positivity),mul_comm (cost _ _ _)]
  exact good.trans (combo_bound B i id e g ok)

include unique unit inv total nz matchAt in
theorem sufficient (r floor : ℕ) (hr : 0 < r) {d : ℝ} (hd : 0 < d)
    (heard : ∀ s : Finset ℕ, s.card = r → (∀ n ∈ s, floor ≤ n) →
      ∃ᶠ i in resolution, Rings B z i s d) :
    ∃ m : ℝ, 0 < m ∧ ∀ N, m ≤ rate F N := by
  apply (common_iff B D sa nn x Ω unit inv total nz z matchAt).mp
  apply (one_per_group B D sa nn x Ω unique unit inv total nz z matchAt r floor hr).mpr
  exact ⟨d/(1+exp 1)^2,by positivity,
    fun s n f => (heard s n f).mono fun i yes => rings_to_mobile B z i yes⟩

#print axioms realize_all
#print axioms combo_bound
#print axioms rings_to_mobile
#print axioms sufficient
end StandingRoom
