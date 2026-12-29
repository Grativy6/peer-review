import HamiltonianLine
/-! Quantitative transfer, including the bottom-state obstruction. -/
open MeasureTheory ProbabilityTheory Filter YM.Blocking YM.OperatorForm YM.PhysicalTime
  YM.Wilson YM.Wilson.TorusProbe YM.Marginal YM.Flux YM.Variational135
  Refresh TurnBack
open scoped ProbabilityTheory InnerProductSpace ComplexOrder Topology
noncomputable section
namespace SecondVoice
set_option maxHeartbeats 5500000
set_option synthInstance.maxHeartbeats 490000
local notation "μ₂" => suHaar 2
local notation "π₂" => defining 2
local notation "hπ₂" => MatrixFamily.rep_continuous (definingFamily 2)

open StandingRoom BothTurns LastSignal LongClock YM.Mosco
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



def energy := -log (edge F)/2
local notation "E" => energy D sa nn x
local notation "Gap" => ContinuumSpectralConclusion D sa S Ω

include nz in
theorem calibrated : q E = edge F := by
  rw [q,sq,← Real.exp_add,energy,show -(-log (edge F)/2) + -(-log (edge F)/2) =
    log (edge F) by ring,Real.exp_log (edge_pos D sa nn x nz)]

include unit inv total nz in
theorem best (u : Uniform D sa nn x) :
    0 < E ∧ Gap E ∧ ∀ t : ℝ, 0 < t → (Gap t ↔ t ≤ E) := by
  obtain ⟨m,hm,g⟩ := (uniform_iff D sa nn x Ω unit inv total nz).mp u
  have iff := spectral_iff D sa nn x Ω unit inv total ⟨0,nz 0⟩
  have h := (iff m hm).mp g
  have k := calibrated D sa nn x nz
  have pos : 0 < E := by
    by_contra! no
    exact (strict_q (no.trans_lt hm)).not_ge (k.le.trans h)
  refine ⟨pos,(iff _ pos).mpr k.ge,fun t ht => (iff _ ht).trans ?_⟩
  constructor
  · intro le
    by_contra! lt
    exact (strict_q lt).not_ge (k.le.trans le)
  intro le
  rcases le.eq_or_lt with h|h
  · subst t; exact k.ge
  exact k.ge.trans (strict_q h).le

include unit inv total nz matchAt unique
theorem alternative (start : ℕ) {d : ℝ} (hd : 0 < d) (test : pairs B z start d) :
    0 < E ∧ Gap E ∧
    (Gap (d/2) ∨ (E < d/2 ∧ ∃ j : ℕ, ∃ y : H, Line D sa nn E y ∧
      (y,(E:ℂ) • y) ∈ D.graph ∧
      Tendsto (fun n => raw D sa nn (x j) n / (edge F)^n)
        atTop (𝓝 (edge F*‖y‖^2)))) := by
  have u := (existence B D sa nn x Ω unique unit inv total nz z matchAt start).mp
    ⟨d,hd,test⟩
  obtain ⟨p,g,h⟩ := best D sa nn x Ω unit inv total nz u
  refine ⟨p,g,?_⟩
  by_cases enough : Gap (d/2)
  · exact .inl enough
  have lt := lt_of_not_ge (mt (h _ (half_pos hd)).mpr enough)
  have notfade : ¬ Fades D sa nn x (edge F) := by
    intro fade
    apply enough
    apply (spectral_iff D sa nn x Ω unit inv total ⟨0,nz 0⟩ _ (half_pos hd)).mpr
    exact transfer B D sa nn x nz z matchAt start (half_pos hd)
      (by rw [show 2*(d/2)=d by ring];exact test) fade
  unfold Fades at notfade
  push Not at notfade
  obtain ⟨j,fail⟩ := notfade
  have mem : x j ∈ D.kerᗮ := by
    rw [unique]
    change x j ∈ (↑(ℂ ∙ Ω)ᗮ : Set H)
    rw [← total]
    exact subset_closure (Submodule.subset_span (Set.mem_range_self j))
  obtain ⟨y,hy,hfix,lim⟩ := visibility D sa nn
    g.2.2.1.2.2.2 mem
  rw [calibrated D sa nn x nz] at lim
  have ny : y ≠ 0 := by intro eq;apply fail; simpa [eq] using lim
  have line := unscale D sa nn hy ny hfix
  exact .inr ⟨lt,j,y,line,generator D sa nn line,lim⟩

theorem reclaim (start : ℕ) {d : ℝ} (hd : 0 < d) (test : pairs B z start d)
    (absent : ∀ y, ¬ Line D sa nn E y) :
    ∀ N, d/2 ≤ rate F N := by
  have a := alternative B D sa nn x Ω unique unit inv total nz z matchAt start hd test
  apply (exact_remaining D sa nn x Ω unit inv total nz (half_pos hd)).mp
  rcases a.2.2 with good|⟨_,_,y,h,_⟩
  · exact good
  exact (absent y h).elim

#print axioms calibrated
#print axioms best
#print axioms alternative
#print axioms reclaim
end SecondVoice
