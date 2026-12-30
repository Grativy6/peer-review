import Maximum
/-! Uniform in the whole centered subspace at one even Wilson site.
The density contrast, number of links and turn multiplier remain visible. -/
open MeasureTheory ProbabilityTheory Filter YM.Blocking YM.OperatorForm YM.PhysicalTime
  YM.Wilson YM.Wilson.TorusProbe YM.Marginal YM.Flux YM.Variational135
  Refresh TurnBack AllAtOnce OrchardDirection
open scoped ProbabilityTheory InnerProductSpace ComplexOrder Topology Classical
noncomputable section
open Pool RareResponse
namespace SiteFloor
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 500000
open SecondVoice StandingRoom BothTurns LastSignal LongClock YM.Mosco
attribute [local instance] LongClock.full
variable {u : ℕ → ℝ} {A : ℝ} (B : Family u A)
variable {i : ℕ × ℕ}
local notation "π₂" => defining 2
local notation "ν" => BothTurns.law i

def fractionAt (i : ℕ × ℕ) (m M : ℝ) (n : ℕ) :=
  m^2 / (2 * (Fintype.card (Edge i):ℝ) * (n:ℝ)^2 * M^2)

theorem positive {m M : ℝ} {n : ℕ} (mp : 0 < m) (hp : 0 < M) (np : 0 < n) :
    0 < fractionAt i m M n := by
  have he : 0 < Fintype.card (Edge i) := Fintype.card_pos
  unfold fractionAt
  positivity

theorem uniform_at (ev : evenSite i)
    {m M : ℝ} (mp : 0 < m) (lo : ∀ x, m ≤ weight (wave B i) x)
    (hi : ∀ x, weight (wave B i) x ≤ M)
    {n : ℕ} (np : 0 < n) (bn : Budget (allowed u i) n)
    {v : series i} (orth : inner ℂ (vac B i) v = 0)
    {F : C(Config i,ℂ)} (id : Represents B i v F) :
    ∃ p : Plan i (beta u i), p.full ∧
      fractionAt i m M n * ‖v‖^2 ≤ RareResponse.reading B i p F := by
  have hp := mp.trans_le ((lo 1).trans (hi 1))
  obtain ⟨z,big⟩ := centered_move B orth id hp hi
  obtain ⟨j,g,ok,top⟩ := largest π₂ (MatrixFamily.rep_continuous (definingFamily 2)) ν F
    (radius_exact (B.coupling_pos (cell i))).1.le
  obtain ⟨p,full,charge⟩ := single B ev mp lo hi F j (g:=g) ok
  let L : ℝ := Fintype.card (Edge i)
  have hL : 0 < L := Nat.cast_pos.mpr Fintype.card_pos
  have cap := SiteFloor.cover ν F bn (sq_nonneg (distMove ν F (AllAtOnce.turn j g))) top z
  have bound := big.trans cap
  have h₁ := (div_le_iff₀ hp).mp bound
  refine ⟨p,full,?_⟩
  unfold fractionAt
  rw [div_mul_eq_mul_div,div_le_iff₀ (show 0 < 2*L*(n:ℝ)^2*M^2 by positivity)]
  change ‖v‖^2 ≤ L * _ * M at h₁
  linarith only [mul_le_mul_of_nonneg_left h₁ (sq_nonneg m),
    mul_le_mul_of_nonneg_left charge (show 0 ≤ 2*L*(n:ℝ)^2*M by positivity)]

def Parameters (i : ℕ × ℕ) (m M : ℝ) (n : ℕ) :=
  0 < m ∧ (∀ x, m ≤ weight (wave B i) x) ∧ (∀ x, weight (wave B i) x ≤ M) ∧
  0 < n ∧ Budget (allowed u i) n

theorem parameters (i : ℕ × ℕ) : ∃ m M n, Parameters B i m M n := by
  let : ConnectedSpace (SU 2) := YM.Spin130.connected
  have c := wc (wave B i)
  obtain ⟨x,_,lo⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty c.continuousOn
  obtain ⟨y,_,hi⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty c.continuousOn
  obtain ⟨n,hn,h⟩ := budget_exists (allowed u i)
    (sizes π₂ (MatrixFamily.rep_continuous (definingFamily 2)) (radius_exact (B.coupling_pos (cell i))).1)
  exact ⟨_,_,n,wpos (wave B i) x ((B.d (cell i)).pos _),
    fun z => lo (Set.mem_univ z),fun z => hi (Set.mem_univ z),hn,h⟩

#print axioms positive
#print axioms uniform_at
#print axioms parameters
end SiteFloor
