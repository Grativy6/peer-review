import Uniform
/-! One positive fraction for all round pairs at a fixed site. -/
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

variable {m M : ℝ} {n : ℕ}

def coefficient (A : ℝ) (i : ℕ × ℕ) (m M : ℝ) (n : ℕ) :=
  fractionAt i m M n / mesh A i

theorem positive_coefficient (par : Parameters B i m M n) :
    0 < coefficient A i m M n :=
  div_pos (SiteFloor.positive par.1
    (par.1.trans_le ((par.2.1 1).trans (par.2.2.1 1))) par.2.2.2.1) (B.spacing_pos _)

theorem each_pair (ev : evenSite i) (par : Parameters B i m M n)
    (z : ℕ → ∀ i, series i) (j l : ℕ) (pos : 0 < startArea B z i j l) :
    RareResponse.Test B z true i j l (coefficient A i m M n) := by
  obtain ⟨v,mem,nz,h,F,id⟩ := centered_endpoint B (x:=chosen B z i j) (y:=chosen B z i l) pos
  obtain ⟨mp,lo,hi,np,bn⟩ := par
  obtain ⟨p,full,le⟩ := uniform_at B ev mp lo hi np bn h id
  refine ⟨v,mem,nz,F,p,fun _ => full,id,?_⟩
  rwa [coefficient,div_mul_cancel₀ _ (B.spacing_pos (cell i)).ne']

theorem site (i : ℕ × ℕ) (ev : evenSite i) :
    ∃ d : ℝ, 0 < d ∧ ∀ (z : ℕ → ∀ i, series i) (j l : ℕ),
      0 < startArea B z i j l → RareResponse.Test B z true i j l d := by
  obtain ⟨m,M,n,h⟩ := parameters B i
  exact ⟨_,positive_coefficient B h,each_pair B ev h⟩

theorem loss (i : ℕ × ℕ) (ev : evenSite i) :
    ∃ d : ℝ, 0 < d ∧ ∀ (z : ℕ → ∀ i, series i) (j l : ℕ),
      0 < startArea B z i j l →
      area2 (wait B i 1 (chosen B z i j)) (wait B i 1 (chosen B z i l)) ≤
        q (rateOf d)^2 * startArea B z i j l := by
  obtain ⟨d,hd,all⟩ := site B i ev
  exact ⟨d,hd,fun z j l pos => RareResponse.at_pair B z hd (all z j l pos)⟩

theorem link_count (i : ℕ × ℕ) :
    Fintype.card (Edge i) = 3 * ((i.2+2)*2^i.1)^3 := by
  simp only [Edge,TorusEdges,Torus3,Fintype.card_prod,Fintype.card_fun,ZMod.card,Fintype.card_fin]
  rw [mul_comm]
  rfl

theorem ceiling (par : Parameters B i m M n) :
    coefficient A i m M n ≤ 1 / (2 * (Fintype.card (Edge i):ℝ) * mesh A i) := by
  obtain ⟨mp,lo,hi,np,_⟩ := par
  have mm := (lo 1).trans (hi 1)
  have hp := mp.trans_le mm
  have hn : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n from np)
  have he : 0 < Fintype.card (Edge i) := Fintype.card_pos
  have ha : 0 < mesh A i := B.spacing_pos _
  unfold coefficient fractionAt
  field_simp
  exact le_trans (pow_le_pow_left₀ mp.le mm 2)
    (le_mul_of_one_le_left (sq_nonneg _) (one_le_pow₀ hn))

#print axioms positive_coefficient
#print axioms each_pair
#print axioms site
#print axioms loss
#print axioms link_count
#print axioms ceiling
end SiteFloor
