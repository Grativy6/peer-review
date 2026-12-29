import OneTickSpace
/-!
One positive movement rate at the original mesh, with an exact
alternative phrased on a finite list of winners.
-/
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


def Mobile (i : ℕ × ℕ) (s : Finset ℕ) (t : ℝ) :=
  ∃ v ∈ combinations B z i s, 0 < ‖v‖ ∧ t*mesh A i*‖v‖^2 ≤ cost B i v

def Test (r floor : ℕ) :=
  ∃ t : ℝ, 0 < t ∧ ∀ s : Finset ℕ, s.card = r → (∀ n ∈ s, floor ≤ n) →
    ∃ᶠ i in resolution, Mobile B z i s t

def Common :=
  ∃ t : ℝ, 0 < t ∧ ∀ n, ∀ᶠ i in resolution,
    0 < t*mesh A i*‖chosen B z i n‖^2 ∧
      t*mesh A i*‖chosen B z i n‖^2 ≤ measured B z i n

include unit inv total nz matchAt in
theorem common_iff : Common B z ↔ Uniform D sa nn x := by
  constructor
  · rintro ⟨t,ht,pass⟩
    have seen : Seen B z (t/2) := by
      intro N
      have : resolution.NeBot := nonempty_resolution
      apply Eventually.frequently
      filter_upwards [pass N] with i h
      refine ⟨N,le_rfl,le_trans ?_ h.2⟩
      exact mul_le_mul_of_nonneg_right
        (by linarith only [Real.add_one_le_exp (-(t/2)*mesh A i)]) (sq_nonneg _)
    exact (uniform_iff D sa nn x Ω unit inv total nz).mpr
      ⟨t/2,half_pos ht,cofinal_suffices B D sa nn x Ω unit inv total nz z matchAt (half_pos ht) seen⟩
  · rintro ⟨m,hm,cap⟩
    obtain ⟨t,ht,lt⟩ := exists_between hm
    have small : ∀ᶠ i in resolution, t*mesh A i < 1 :=
      ((mesh_zero A).const_mul t).eventually (gt_mem_nhds (by simp))
    refine ⟨t,ht,fun n => ?_⟩
    filter_upwards [threshold B D sa nn x nz z matchAt n ht (lt.trans_le (cap n)),
      live_at B D sa nn x nz z matchAt n,small] with i h p a
    have k : 0 < t*mesh A i := mul_pos ht (B.spacing_pos (cell i))
    have e := BothTurns.linear k.le a.le
    rw [← neg_mul] at e
    exact ⟨mul_pos k p,(mul_le_mul_of_nonneg_right e p.le).trans (h n le_rfl)⟩

include unique unit inv total nz matchAt
theorem many_slow (no : ¬ Uniform D sa nn x) (r floor b : ℕ) (hr : 0 < r)
    {t e : ℝ} (ht : 0 < t) (he : 0 < e) :
    ∃ s : Finset ℕ, s.card = r ∧ (∀ n ∈ s, floor ≤ n) ∧
      ∀ᶠ i in resolution, Quiet B z i b e s ∧
        ∀ v ∈ combinations B z i s, cost B i v ≤ t*mesh A i*‖v‖^2 := by
  let c := (2*(r:ℝ))⁻¹
  have hc : 0 < c := by unfold c; positivity
  have g := mt (uniform_iff D sa nn x Ω unit inv total nz).mpr no
  have p : 0 < c^2*t/2 := by positivity
  obtain ⟨N,fail⟩ := obstruction B D sa nn x Ω unit inv total nz z matchAt p
    (fun h => g ⟨_,p,h⟩)
  obtain ⟨s,k,late,h⟩ := pack B D sa nn x Ω unique unit inv total nz z matchAt
    g b (mul_pos he hc) hc (max N floor) r
  have dim : s.card*c ≤ (1:ℝ)/2 := by
    rw [k]; unfold c
    have pr : 0 < (r:ℝ) := by exact_mod_cast hr
    field_simp
    exact le_rfl
  refine ⟨s,k,fun n hn => (le_max_right _ _).trans (late n hn),?_⟩
  filter_upwards [h,fail] with i crowd loses
  exact ⟨combine B z hc he dim crowd,combine_tick B z hc ht dim crowd
    (fun n hn => loses n ((le_max_left _ _).trans (late n hn)))⟩

theorem one_per_group (r floor : ℕ) (hr : 0 < r) :
    Common B z ↔ Test B z r floor := by
  constructor
  · rintro ⟨t,ht,pass⟩
    refine ⟨t,ht,?_⟩
    intro s card _
    obtain ⟨n,hn⟩ := Finset.card_pos.mp (card.symm ▸ hr : 0 < s.card)
    have : resolution.NeBot := nonempty_resolution
    apply Eventually.frequently
    filter_upwards [pass n] with i ok
    refine ⟨chosen B z i n,Submodule.subset_span ⟨⟨n,hn⟩,rfl⟩,?_,ok.2⟩
    exact norm_pos_iff.mpr (fun h => by have l := ok.1; simp [h] at l)
  rintro ⟨t,ht,pass⟩
  by_contra no
  have bad := mt (common_iff B D sa nn x Ω unit inv total nz z matchAt).mpr no
  obtain ⟨s,k,l,h⟩ := many_slow B D sa nn x Ω unique unit inv total nz z matchAt
    bad r floor 1 hr (half_pos ht) zero_lt_one
  obtain ⟨i,⟨v,mem,pos,moves⟩,_,low⟩ := ((pass s k l).and_eventually h).exists
  have p := mul_pos (mul_pos ht (B.spacing_pos (cell i))) (sq_pos_of_pos pos)
  change 0 < t*mesh A i*‖v‖^2 at p
  linarith only [moves,low v mem,p]

#print axioms common_iff
#print axioms many_slow
#print axioms one_per_group
end StandingRoom
