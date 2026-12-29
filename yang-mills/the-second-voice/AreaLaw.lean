import AreaUpper
/-! A scalar limit for every edge, including the gapless case.
The order is volume, refinement, later round, earlier round (inside out).
No convention on a zero denominator carries any information. -/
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



def stages : Filter (ℕ × ℕ × ℕ × ℕ) :=
  (atTop : Filter ℕ).curry ((atTop : Filter ℕ).curry resolution)

def startArea (i : ℕ × ℕ) (j n : ℕ) :=
  area2 (chosen B z i j) (chosen B z i n)

def fraction (t : ℕ × ℕ × ℕ × ℕ) :=
  let i := t.2.2
  let P := wait B i 1
  Real.sqrt (area2 (P (chosen B z i t.1)) (P (chosen B z i t.2.1)) /
    startArea B z i t.1 t.2.1)

theorem read_iff {c : ℝ} (hc : 0 ≤ c) (i : ℕ × ℕ) (j n : ℕ) :
    shrunk B z i j n c ↔
      0 < startArea B z i j n ∧ fraction B z (j,n,i) ≤ c := by
  unfold shrunk fraction startArea
  dsimp only
  apply and_congr_right
  intro pos
  rw [Real.sqrt_le_left hc,div_le_iff₀ pos]

include nz matchAt in
theorem ratio_limit (fade : Fades D sa nn x (edge F)) :
    (∀ᶠ t in stages, t.1 < t.2.1 ∧ 0 < startArea B z t.2.2 t.1 t.2.1) ∧
    Tendsto (fraction B z) stages (𝓝 (edge F)) := by
  have valid : ∀ᶠ t in stages, t.1 < t.2.1 ∧ 0 < startArea B z t.2.2 t.1 t.2.1 := by
    apply eventually_curry_iff.mpr
    filter_upwards with j
    apply eventually_curry_iff.mpr
    filter_upwards [eventually_gt_atTop j,upper B D sa nn x nz z matchAt
      (lt_add_of_pos_right _ zero_lt_one) fade j] with n hn h
    exact h.mono (fun _ p => ⟨hn,p.1⟩)
  refine ⟨valid,tendsto_order.mpr ⟨?_,?_⟩⟩
  · intro r lt
    obtain ⟨c,hc,cr⟩ := exists_between (max_lt lt (edge_pos D sa nn x nz))
    have p := (le_max_right _ _).trans_lt hc
    by_contra no
    have small := (not_eventually.mp no).and_eventually valid
    have h : reads B z c := by
      apply ((frequently_curry_iff _).mp small).mono
      intro j w
      apply ((frequently_curry_iff _).mp w).mono
      intro n k
      obtain ⟨i,_,l,_⟩ := k.exists
      refine ⟨l,?_⟩
      exact k.mono fun i t => (read_iff B z p.le i j n).mpr
        ⟨t.2.2,(le_of_not_gt t.1).trans ((le_max_left _ _).trans hc.le)⟩
    exact cr.not_ge (faded_bound B D sa nn x nz z matchAt (to_series B z p h) fade)
  · intro r lt
    obtain ⟨c,hc,cr⟩ := exists_between lt
    have p := (edge_pos D sa nn x nz).trans hc
    apply eventually_curry_iff.mpr
    filter_upwards with j
    apply eventually_curry_iff.mpr
    filter_upwards [upper B D sa nn x nz z matchAt hc fade j] with n h
    exact h.mono fun i v => ((read_iff B z p.le i j n).mp v).2.trans_lt cr

open YM.Joint YM.Reflection YM.Ordered YM.RealTime
variable (U : R4 → H ≃ₗᵢ[ℂ] H)
    (add : ∀ a b y, U (a+b) y = U a (U b y))
    (clockU : ∀ t y, U (timeVector t) y = flow D sa t y)
    (boost : Boosts U)

include unit inv total unique nz add clockU boost in
theorem vanishes : Fades D sa nn x (edge F) := by
  rcases (ceiling (fun j => shape D sa nn (x j))).eq_or_lt with eq|lt
  · change edge F = 1 at eq
    rw [eq]
    intro j
    simp only [one_pow,div_one]
    exact cool_label D sa nn x Ω unique total j
  have he : 0 < energy D sa nn x :=
    div_pos (neg_pos.mpr (Real.log_neg (edge_pos D sa nn x nz) lt)) (by norm_num)
  have g := (spectral_iff D sa nn x Ω unit inv total ⟨0,nz 0⟩ _ he).mpr
    (calibrated D sa nn x nz).ge
  have mem (j) : x j ∈ D.kerᗮ := by
    rw [unique]
    change x j ∈ (↑(ℂ ∙ Ω)ᗮ : Set H)
    rw [← total];exact subset_closure (Submodule.subset_span (Set.mem_range_self j))
  have f := if_silent D sa nn g.2.2.1.2.2.2
    (no_line D sa nn x Ω total U add clockU boost he) x mem
  rwa [calibrated D sa nn x nz] at f

include unit inv total unique nz matchAt add clockU boost
theorem area_law :
    (∀ᶠ t in stages, t.1 < t.2.1 ∧ 0 < startArea B z t.2.2 t.1 t.2.1) ∧
    Tendsto (fraction B z) stages (𝓝 (edge F)) ∧
    Tendsto (fun t => -log (fraction B z t)/2) stages (𝓝 (energy D sa nn x)) := by
  have f := vanishes D sa nn x Ω unique unit inv total nz U add clockU boost
  obtain ⟨ok,h⟩ := ratio_limit B D sa nn x nz z matchAt f
  exact ⟨ok,h,(h.log (edge_pos D sa nn x nz).ne').neg.div_const 2⟩

theorem area_iff :
    Common B z ↔ ∃ c : ℝ, 0 < c ∧ c < 1 ∧ reads B z c := by
  constructor
  · intro ok
    have u := (common_iff B D sa nn x Ω unit inv total nz z matchAt).mp ok
    obtain ⟨p,_,_⟩ := best D sa nn x Ω unit inv total nz u
    have l : edge F < 1 := by
      rw [← calibrated D sa nn x nz,← show q 0 = 1 by simp [q]]
      exact strict_q p
    obtain ⟨c,hc,lt⟩ := exists_between l
    exact ⟨c,(edge_pos D sa nn x nz).trans hc,lt,
      area_frequent B D sa nn x nz z matchAt hc
        (vanishes D sa nn x Ω unique unit inv total nz U add clockU boost)⟩
  rintro ⟨c,hc,lt,hits⟩
  exact first_answer B D sa nn x Ω unique unit inv total nz z matchAt hc lt hits

#print axioms read_iff
#print axioms ratio_limit
#print axioms vanishes
#print axioms area_law
#print axioms area_iff
end SecondVoice
