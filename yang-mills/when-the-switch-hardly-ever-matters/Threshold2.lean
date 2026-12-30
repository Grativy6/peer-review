import Comparison
import Survival
/-! Adapt the published pooled-response threshold to weighted second moments.
The new estimate at_pair covers both mask rules. -/
open MeasureTheory ProbabilityTheory Filter YM.Blocking YM.OperatorForm YM.PhysicalTime
  YM.Wilson YM.Wilson.TorusProbe YM.Marginal YM.Flux YM.Variational135
  Refresh TurnBack
open scoped ProbabilityTheory InnerProductSpace ComplexOrder Topology Classical
noncomputable section
open Pool
namespace RareResponse
open AllAtOnce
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



variable {strict : Bool}

def Test (strict : Bool) (i : ℕ × ℕ) (j n : ℕ) (d : ℝ) :=
  ∃ v ∈ Submodule.span ℂ ({wait B i 1 (chosen B z i j),wait B i 1 (chosen B z i n)}: Set (series i)),
    v ≠ 0 ∧ ∃ (ψ : C(Config i,ℂ)) (p : Plan i (beta u i)),
      (strict = true → p.full) ∧ Represents B i v ψ ∧
        d*mesh A i*‖v‖^2 ≤ reading B i p ψ

theorem retains {d : ℝ} (old : Late (Hits B z strict) d) : Late (Test B z strict) d := by
  apply transport old
  rintro i j n ⟨v,mem,nz,ψ,p,rule,id,h⟩
  exact ⟨v,mem,nz,ψ,p,rule,id,h.trans (improves B p ψ)⟩

variable {i : ℕ × ℕ} {j n : ℕ} {d : ℝ}
theorem at_pair {strict : Bool} (hd : 0 < d) (test : Test B z strict i j n d) :
    area2 (wait B i 1 (chosen B z i j)) (wait B i 1 (chosen B z i n)) ≤
      q (rateOf d)^2 * startArea B z i j n := by
  obtain ⟨v,mem,nz,ψ,p,_,id,ok⟩ := test
  have k₀ : 1 ≤ (k (mesh A i):ℝ)*mesh A i :=
    (div_le_iff₀ (B.spacing_pos (cell i))).mp (Nat.le_ceil _)
  apply (RareResponse.area B _ _ v mem nz p id).trans
  apply mul_le_mul_of_nonneg_right _ (area_nn _ _)
  simp only [q,← Real.exp_nat_mul,Real.exp_le_exp]
  push_cast
  unfold rateOf
  have hp := price_pos
  have hv := norm_pos_iff.mpr nz
  have h := mul_le_mul_of_nonneg_left ok (Nat.cast_nonneg (α:=ℝ) (k (mesh A i)))
  have b := mul_le_mul_of_nonneg_right k₀ (show 0 ≤ d*‖v‖^2 by positivity)
  field_simp
  linarith only [h,b]

theorem as_readings {d : ℝ} (hd : 0 < d)
    (late : ∀ᶠ t in stages, t.1 < t.2.1 ∧ 0 < startArea B z t.2.2 t.1 t.2.1)
    (h : Late (Test B z strict) d) : reads B z (q (rateOf d)) := by
  obtain h₁ := (eventually_curry_iff.mp late)
  apply (h.and_eventually h₁).mono
  rintro j ⟨k,s⟩
  apply (k.and_eventually (eventually_curry_iff.mp s)).mono
  rintro n ⟨⟨l,f⟩,t⟩
  exact ⟨l,(f.and_eventually t).mono fun i a => ⟨a.2.2,at_pair B z hd a.1⟩⟩

include unique unit inv total nz matchAt in
theorem common {d : ℝ} (hd : 0 < d) (many : Late (Test B z strict) d) :
    Common B z := by
  by_contra no
  have high : edge F = 1 := by
    apply le_antisymm (ceiling (fun j => shape D sa nn (x j)))
    by_contra! lt
    have e := (positive_iff D sa nn x Ω unit inv total ⟨0,nz 0⟩).mpr (by linarith)
    exact no ((common_iff B D sa nn x Ω unit inv total nz z matchAt).mpr
      ((uniform_iff D sa nn x Ω unit inv total nz).mpr e))
  have fade : Fades D sa nn x (edge F) := by
    rw [high]
    intro j
    simp only [one_pow,div_one]
    exact cool_label D sa nn x Ω unique total j
  have p : q (rateOf d) < 1 := by
    rw [← show q 0 = 1 by simp [q]]
    exact strict_q (rate_pos hd)
  have valid := (ratio_limit B D sa nn x nz z matchAt fade).1
  exact no (first_answer B D sa nn x Ω unique unit inv total nz z matchAt
    (q_pos _) p (as_readings B z hd valid many))

open YM.Joint YM.Reflection YM.Ordered YM.RealTime
variable (U : R4 → H ≃ₗᵢ[ℂ] H)
    (add : ∀ a b y, U (a+b) y = U a (U b y))
    (clockU : ∀ t y, U (timeVector t) y = flow D sa t y)
    (boost : Boosts U)

include unique unit inv total nz matchAt add clockU boost in
theorem threshold {d : ℝ} (hd : 0 < d) (many : Late (Test B z strict) d) :
    ContinuumSpectralConclusion D sa S Ω (rateOf d) ∧
      ∀ N, rateOf d ≤ rate F N := by
  have valid := (area_law B D sa nn x Ω unique unit inv total nz z matchAt U add clockU boost).1
  have h := common_lower B D sa nn x Ω unique unit inv total nz z matchAt
    U add clockU boost (rate_pos hd) (to_series B z (q_pos _) (as_readings B z hd valid many))
  exact ⟨(exact_remaining D sa nn x Ω unit inv total nz (rate_pos hd)).mpr h.1,h.1⟩

include unique unit inv total nz matchAt in
theorem slow_test {c d : ℝ} (hc : 0 ≤ c) (lt : c < 1)
    (hd : 0 < d)
    (cond : Late (fun i j n e => Survives B z i j n c → Test B z strict i j n e) d) :
    Common B z := by
  by_contra no
  have survive := if_no_common B D sa nn x Ω unique unit inv total nz z matchAt no hc lt
  apply no
  apply RareResponse.common B D sa nn x Ω unique unit inv total nz z matchAt
    (strict:=strict) hd
  apply (cond.and_eventually (eventually_curry_iff.mp survive)).mono
  rintro j ⟨hj,sj⟩
  apply (hj.and_eventually (eventually_curry_iff.mp sj)).mono
  rintro n ⟨⟨jn,hn⟩,sn⟩
  exact ⟨jn,(hn.and_eventually sn).mono fun i hi => hi.1 hi.2⟩

#print axioms retains
#print axioms at_pair
#print axioms as_readings
#print axioms common
#print axioms threshold
#print axioms slow_test
end RareResponse
