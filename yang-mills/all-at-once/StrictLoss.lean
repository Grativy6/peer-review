import LiveGrid
/-! A positive charge for each nonflat pair, with its actual cutoff.
The resulting number may depend on both ages and the site. -/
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



variable (z : ℕ → ∀ i, series i)

theorem off_vacuum (i : ℕ × ℕ) (x y : series i) (pos : 0 < area2 x y) :
    x ∉ ℂ ∙ vac B i ∨ y ∉ ℂ ∙ vac B i := by
  by_contra! both
  obtain ⟨a,rfl⟩ := Submodule.mem_span_singleton.mp both.1
  obtain ⟨b,rfl⟩ := Submodule.mem_span_singleton.mp both.2
  rw [scale_right,AllAtOnce.flip,scale_right] at pos
  have eq : area2 (vac B i) (vac B i) = 0 := by
    rw [area2,norm_vac,show ‖vac B i‖ = 1 from B.un _,norm_one]
    norm_num
  simp [eq] at pos

theorem finite_test (i : ℕ × ℕ) (ev : evenSite i) (j n : ℕ)
    (pos : 0 < startArea B z i j n) :
    ∃ d : ℝ, 0 < d ∧ EndTest B z i j n d := by
  let x := chosen B z i j
  let y := chosen B z i n
  obtain ⟨v,mem,nv⟩ : ∃ v : series i, wait B i 1 v ∈ Submodule.span ℂ
      ({wait B i 1 x,wait B i 1 y} : Set (series i)) ∧ v ∉ ℂ ∙ vac B i := by
    rcases off_vacuum B i x y pos with a|b
    · exact ⟨x,Submodule.subset_span (by simp),a⟩
    exact ⟨y,Submodule.subset_span (by simp),b⟩
  obtain ⟨F,id,nc⟩ := active B i v nv
  obtain ⟨p,yes⟩ := detects B i ev F nc
  have live : wait B i 1 v ≠ 0 := by
    intro k
    apply survives B i v nv
    rw [k];exact Submodule.zero_mem _
  have m : 0 < mesh A i * ‖wait B i 1 v‖^2 :=
    mul_pos (B.spacing_pos _) (sq_pos_of_pos (norm_pos_iff.mpr live))
  refine ⟨_,div_pos yes m,_,mem,live,F,p,id,?_⟩
  rw [mul_assoc,div_mul_cancel₀ _ m.ne']

theorem strict_drop (i : ℕ × ℕ) (ev : evenSite i) (j n : ℕ)
    (pos : 0 < startArea B z i j n) :
    fraction B z (j,n,i) < 1 := by
  obtain ⟨d,p,t⟩ := finite_test B z i ev j n pos
  have h := pair_bound B z i j n p t
  have lt : q (rateOf d) < 1 := by
    rw [← show q 0 = 1 by simp [q]]
    exact strict_q (rate_pos p)
  exact ((read_iff B z (q_pos _).le i j n).mp ⟨pos,h⟩).2.trans_lt lt

#print axioms off_vacuum
#print axioms finite_test
#print axioms strict_drop
end AllAtOnce
