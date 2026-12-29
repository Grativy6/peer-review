import OldSignals
/-! The list of round numbers is frozen before either lattice limit.
The winning labels themselves may differ across the lattices. -/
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


def Filled (i : ℕ × ℕ) (b : ℕ) (e : ℝ) (n : ℕ) :=
  0 < ‖chosen B z i n‖ ∧
    ‖chosen B z i n - wait B i b (chosen B z i n)‖ < e*‖chosen B z i n‖

def Crowd (i : ℕ × ℕ) (b : ℕ) (e c : ℝ) (ages : Finset ℕ) :=
  (∀ n ∈ ages, Filled B z i b e n) ∧
  ∀ j ∈ ages, ∀ n ∈ ages, j < n → ¬ Near B z i j n c

def Limited (b r : ℕ) (e c : ℝ) :=
  ∀ ages : Finset ℕ, ages.card = r → ∃ᶠ i in resolution, ¬ Crowd B z i b e c ages

variable (noGap : ¬ ∃ m : ℝ, 0 < m ∧ ContinuumSpectralConclusion D sa (heatFlow D sa nn) Ω m)

include unique unit inv total nz matchAt noGap in
theorem pack (b : ℕ) {e c : ℝ} (he : 0 < e) (hc : 0 < c)
    (floor r : ℕ) :
    ∃ ages : Finset ℕ, ages.card = r ∧ (∀ n ∈ ages, floor ≤ n) ∧
      ∀ᶠ i in resolution, Crowd B z i b e c ages := by
  obtain ⟨N,slow⟩ := all_frozen B D sa nn x Ω unit inv total nz z matchAt noGap b he
  induction r with
  | zero =>
    exact ⟨∅,rfl,by simp,Eventually.of_forall fun i => by simp [Crowd]⟩
  | succ r ih =>
    obtain ⟨s,card,minimal,prior⟩ := ih
    let top := s.sup id
    have bound : ∀ j ∈ s, j ≤ top := fun j hj => Finset.le_sup (f:=id) hj
    obtain ⟨M,away⟩ := escape B D sa nn x Ω unique unit inv total nz z matchAt noGap top hc
    let k := top+N+M+floor+1
    have above : top < k := by unfold k;omega
    have fresh : k ∉ s := fun h => above.not_ge (bound k h)
    refine ⟨insert k s,by rw [Finset.card_insert_of_notMem fresh,card],?_,?_⟩
    · intro n hn
      rcases Finset.mem_insert.mp hn with rfl|h
      · unfold k;omega
      · exact minimal _ h
    filter_upwards [slow,prior,away] with i frozen old new
    constructor
    · intro n hn
      rcases Finset.mem_insert.mp hn with hn|h
      · subst n
        exact frozen k (by unfold k;omega)
      exact old.1 n h
    intro j hj n hn lt
    rcases Finset.mem_insert.mp hn with a|a
    · subst n
      exact new k (by unfold k;omega) j
        (bound j ((Finset.mem_insert.mp hj).resolve_left lt.ne))
    have small := bound n a
    have oldj := (Finset.mem_insert.mp hj).resolve_left (by omega)
    exact old.2 _ oldj _ a lt

include unique unit inv total nz matchAt in
theorem capacity {b r : ℕ} {e c : ℝ} (he : 0 < e) (hc : 0 < c)
    (room : Limited B z b r e c) :
    ∃ m : ℝ, 0 < m ∧ ∀ N, m ≤ rate F N := by
  suffices ∃ m : ℝ, 0 < m ∧ ContinuumSpectralConclusion D sa S Ω m by
    obtain ⟨m,hm,g⟩ := this
    exact ⟨m,hm,(exact_remaining D sa nn x Ω unit inv total nz hm).mp g⟩
  by_contra no
  obtain ⟨s,card,_,busy⟩ := pack B D sa nn x Ω unique unit inv total nz z matchAt no b he hc 0 r
  exact room s card (busy.mono fun _ h => not_not_intro h)

#print axioms pack
#print axioms capacity
end StandingRoom
