import AcrossCutoffs

/-!
The long-clock comparison can now be used at a single chosen
direction on cofinal sites, with neither a fixed trajectory length
nor a separate lower bound on the raw fractional displacement.
-/
open MeasureTheory ProbabilityTheory Filter YM.Blocking YM.OperatorForm YM.PhysicalTime
  YM.Wilson YM.Wilson.TorusProbe YM.Marginal YM.Flux YM.Variational135
  Refresh TurnBack
open scoped ProbabilityTheory InnerProductSpace ComplexOrder Topology
noncomputable section
namespace LastSignal
set_option maxHeartbeats 5500000
set_option synthInstance.maxHeartbeats 490000
local notation "μ₂" => suHaar 2
local notation "π₂" => defining 2
local notation "hπ₂" => MatrixFamily.rep_continuous (definingFamily 2)

open LongClock Real YM.Mosco
attribute [local instance] LongClock.full
variable {u : ℕ → ℝ} {A : ℝ} (B : Family u A)

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (D : H →ₗ.[ℂ] H) (sa : IsSelfAdjoint D)
    (nn : ∀ u : D.domain, 0 ≤ (inner ℂ u.val (D u)).re)
local notation "S" => heatFlow D sa nn
variable (x : ℕ → H) (Ω : H) (unit : ‖Ω‖ = 1) (inv : Ω ∈ D.ker)
    (total : closure (↑(Submodule.span ℂ (Set.range x)) : Set H) = ↑(ℂ ∙ Ω)ᗮ)
    (nz : ∀ i, x i ≠ 0)
local notation "F" => (fun i => score D sa nn (x i))

variable (z : ℕ → ∀ i, series i)
    (matchAt : ∀ j, ∃ b, Tendsto (see B (z j) 1) resolution (𝓝 b) ∧
      ∀ n, Tendsto (see B (z j) (2*(n+1))) resolution (𝓝 (raw D sa nn (x j) n)))
local notation "W" => (choose circuit F 1)

def entry (i : ℕ × ℕ) (n : ℕ) :=
  (trans B i ^ ((n+1) * k (mesh A i))) (z (winner B z i n) i)

theorem prep (i : ℕ × ℕ) (n : ℕ) :
    hot (trans B i) (mesh A i) (entry B z i n) =
      prepared B (z (winner B z i n)) n i := by
  unfold hot entry prepared k
  rw [← mul_apply_eq_comp,← pow_add]
  congr 2
  ring

def charge (a β s : ℝ) := 64*a+16*(a*√β*s)

theorem slab_pays (i : ℕ × ℕ) (n : ℕ) (m : ℝ)
    {J K L : Type*} [NormedAddCommGroup J] [InnerProductSpace ℝ J] [CompleteSpace J]
    [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]
    [NormedAddCommGroup L] [InnerProductSpace ℝ L] [CompleteSpace L]
    {s h : ℝ} (test : Slab (trans B i) (entry B z i n) J K L (mesh A i) (beta u i) s h)
    (pay : m*charge (mesh A i) (beta u i) s*mass (trans B i) (entry B z i n) (mesh A i) ≤ h) :
    Here B z i n m := by
  rw [Here,detect_iff,← prep]
  by_cases ne : entry B z i n ≠ 0
  · have ha := B.spacing_pos (cell i)
    have l := B.law (cell i)
    have h := LongClock.bound _ _ ha l test (heated_pos _ _ ha l ne)
    exact to_cap test.1 (sq_nonneg _) h.2.1 pay le_rfl
  simp only [not_ne_iff.mp ne,hot,map_zero,inner_zero_right,Complex.zero_re,norm_zero,
    zero_pow (by decide : 2 ≠ 0),mul_zero,le_refl]

include unit inv total nz matchAt
theorem one_slab (J K L : ℕ × ℕ → Type*)
    [∀ i, NormedAddCommGroup (J i)] [∀ i, InnerProductSpace ℝ (J i)] [∀ i, CompleteSpace (J i)]
    [∀ i, NormedAddCommGroup (K i)] [∀ i, InnerProductSpace ℝ (K i)] [∀ i, CompleteSpace (K i)]
    [∀ i, NormedAddCommGroup (L i)] [∀ i, InnerProductSpace ℝ (L i)] [∀ i, CompleteSpace (L i)]
    {m : ℝ} (hm : 0 < m)
    (motion : Cofinal resolution fun i n => ∃ s h,
      Slab (trans B i) (entry B z i n) (J i) (K i) (L i) (mesh A i) (beta u i) s h ∧
      m*charge (mesh A i) (beta u i) s*mass (trans B i) (entry B z i n) (mesh A i) ≤ h) :
    ContinuumSpectralConclusion D sa S Ω m := by
  apply cofinal_suffices B D sa nn x Ω unit inv total nz z matchAt hm
  intro N
  apply (motion N).mono
  rintro i ⟨n,hn,_,_,test,pay⟩
  exact ⟨n,hn,slab_pays B z i n m test pay⟩

theorem all_directions {m : ℝ} (hm : 0 < m) (seen : Seen B z m) :
    0 < 2*(1-q m) ∧
    ∀ v ∈ (ℂ ∙ Ω)ᗮ, ∀ n, 2*(1-q m)*raw D sa nn v n ≤
        2*(raw D sa nn v n - raw D sa nn v (n+1)) := by
  have gap := cofinal_suffices B D sa nn x Ω unit inv total nz z matchAt hm seen
  have less := strict_q hm
  rw [show q 0 = 1 by simp [q]] at less
  refine ⟨by linarith only [less],?_⟩
  intro v hv n
  obtain ⟨law,gen⟩ := heat_laws D sa nn
  have orth : v ∈ D.kerᗮ := by rw [gap.2.1];exact hv
  have ht : ((S 1)^(n+1)) v ∈ D.kerᗮ := by
    rw [(ShortTime.heat_law D sa nn).unit]
    exact orbit_mem_complement law D sa gen orth _ (by positivity)
  have b := (centeredDecay_iff D sa m).mp gap.2.2.1.2.2.2 1 zero_le_one _ ht
  rw [mul_one] at b
  have t := pow_le_pow_left₀ (norm_nonneg _) b 2
  rw [mul_pow] at t
  rw [read,read,pow_succ' (S 1) (n+1),mul_apply_eq_comp,q]
  linarith only [t]

#print axioms prep
#print axioms slab_pays
#print axioms one_slab
#print axioms all_directions
end LastSignal

