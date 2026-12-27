import Bounds
import Counter

/-! The endpoint decks on 128 equally likely cards. x is the expected
number of all-four events per 128 trials, with x=1/4 at full independence.
Intermediate laws are mixtures, so fractional counts are allowed. -/
noncomputable section
namespace Voter.Bench

def reference := product (1/4) (1/4) (1/4) (1/8)
def deck (x : ℝ) := panel (1/4) (1/8) (x/128)
def Eligible (w : Table) := Law w ∧ Same w reference

theorem triple (x : ℝ) : Same (deck x) reference := panel_same ..

theorem eligible (x : ℝ) : Eligible (deck x) ↔ 0 ≤ x ∧ x ≤ 1 := by
  have b := @feasible (1/4) (1/8) (x/128) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨fun h => ?_,fun h => ⟨b.mpr ?_,triple x⟩⟩
  · obtain ⟨l,r⟩ := b.mp h.1
    constructor <;> linarith
  · constructor <;> linarith [h.1,h.2]

theorem complete {w : Table} (h : Eligible w) : ∃ x : ℝ, 0 ≤ x ∧ x ≤ 1 ∧ w = deck x := by
  have hh : w = deck (128*w true true true true) := by
    unfold deck
    rw [show 128*w true true true true / 128 = w true true true true by ring]
    exact recover h.2
  obtain ⟨l,r⟩ := (eligible _).mp (hh ▸ h)
  exact ⟨_,l,r,hh⟩

theorem model : deck (1/4) = reference := by
  funext a b c v
  unfold deck panel shift reference
  norm_num

theorem losses (x : ℝ) : risk (deck x) = (30+4*x)/128 := by
  rw [deck,panel_risk,formula];ring

theorem three_readings :
    risk (deck 0) = 30/128 ∧ risk reference = 31/128 ∧ risk (deck 1) = 34/128 := by
  rw [← model,losses,losses,losses]
  norm_num

theorem exact_range (r : ℝ) :
    (∃ w, Eligible w ∧ risk w = r) ↔ 30/128 ≤ r ∧ r ≤ 34/128 := by
  constructor
  · rintro ⟨w,h,rfl⟩
    obtain ⟨x,l,u,rfl⟩ := complete h
    rw [losses]
    constructor <;> linarith
  · rintro ⟨l,u⟩
    exact ⟨deck ((128*r-30)/4),(eligible _).mpr ⟨by linarith,by linarith⟩,by rw [losses];ring⟩

theorem silent :
    Eligible (deck 0) ∧ Eligible (deck 1) ∧ Same (deck 0) (deck 1) ∧
    readout (1/2) (deck 0) = readout (1/2) (deck 1) ∧
    risk (deck 0) < 1/4 ∧ 1/4 < risk (deck 1) := by
  have h := (triple 0).trans (triple 1).symm
  refine ⟨(eligible _).mpr (by norm_num),(eligible _).mpr (by norm_num),
    h,h.balanced,?_,?_⟩ <;> rw [losses] <;> norm_num

theorem counter_zero : rate counter 0 (deck 0) = 68/128 := by
  norm_num [rate,total,counter,readout,divided,vote,deck,panel,shift,alt,parity,product,mass]

theorem counter_one : rate counter 1 (deck 0) = 60/128 := by
  norm_num [rate,total,counter,readout,divided,vote,deck,panel,shift,alt,parity,product,mass]

theorem single_mix (w : Table) (b : ℝ) :
    rate counter b w = (1-b)*rate counter 0 w + b*rate counter 1 w := by
  simp only [rate,total,readout]
  ring

theorem signal (b x : ℝ) :
    rate counter b (deck x) = b + (1-2*b)*((68+8*x)/128) := by
  have d := ((triple x).trans (triple 0).symm).difference b
  rw [losses,losses,single_mix (deck 0),counter_zero,counter_one] at d
  linarith

theorem quarter {w : Table} (h : Eligible w) :
    risk w = rate counter (1/4) w - 36/128 := by
  obtain ⟨x,_,_,rfl⟩ := complete h
  rw [signal,losses]
  ring

#print axioms triple
#print axioms eligible
#print axioms complete
#print axioms model
#print axioms losses
#print axioms three_readings
#print axioms exact_range
#print axioms silent
#print axioms signal
#print axioms quarter
end Voter.Bench
