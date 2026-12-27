import Decks

/-! Conditional fault laws may differ between intended zero and one.
Both must remain fixed across tests. The instrument retains the joint
distribution of the four raw taps, without the intended bit per row. -/
noncomputable section
namespace Voter.Bench

def mix (b : ℝ) (s t : Table) : Table := fun a c d q =>
  (1-b)*readout 0 s a c d q + b*readout 1 t a c d q

def light (w : Table) := total fun x y z q => counter x y z q * w x y z q
def target (s t : Table) := (risk s + risk t)/2

theorem agrees (w : Table) (b : ℝ) : mix b w w = readout b w := by
  funext a c d q
  unfold mix readout
  ring

theorem reading (b : ℝ) (s t : Table) :
    light (mix b s t) = (1-b)*rate counter 0 s + b*rate counter 1 t := by
  simp only [light,mix,rate,total];ring

theorem level (b x y : ℝ) :
    light (mix b (deck x) (deck y)) = ((1-b)*(68+8*x) + b*(60-8*y))/128 := by
  rw [reading,signal,signal]
  ring

theorem target_rate (x y : ℝ) :
    target (deck x) (deck y) = (30+2*(x+y))/128 := by
  rw [target,losses,losses];ring

theorem two_rates {s t : Table} (hs : Eligible s) (ht : Eligible t) :
    target s t = 7/32 +
      (light (mix (1/4) s t) - light (mix (3/4) s t))/2 := by
  obtain ⟨x,_,_,rfl⟩ := complete hs
  obtain ⟨y,_,_,rfl⟩ := complete ht
  rw [target_rate,level,level]
  ring

theorem two_identify {b c : ℝ} (hne : b ≠ c) {s t s' t' : Table}
    (hs : Eligible s) (ht : Eligible t) (hs' : Eligible s') (ht' : Eligible t')
    (hb : light (mix b s t) = light (mix b s' t'))
    (hc : light (mix c s t) = light (mix c s' t')) : s = s' ∧ t = t' := by
  obtain ⟨x,_,_,rfl⟩ := complete hs
  obtain ⟨y,_,_,rfl⟩ := complete ht
  obtain ⟨u,_,_,rfl⟩ := complete hs'
  obtain ⟨v,_,_,rfl⟩ := complete ht'
  rw [level,level] at hb hc
  have aux : (c-b)*(x+y-u-v) = 0 := by linarith
  have k := (mul_eq_zero.mp aux).resolve_left (sub_ne_zero.mpr (Ne.symm hne))
  have h1 : x = u := by linarith [congrArg (fun r => b*r) k]
  have h2 : y = v := by linarith
  exact ⟨congrArg deck h1,congrArg deck h2⟩

theorem deck_as_shift (x : ℝ) : deck x = shift (deck 0) (x/128) := by
  have h := ((triple x).trans (triple 0).symm).classify
  have f (y : ℝ) : deck y true true true true = y/128 := all_four ..
  rw [f,f,zero_div,sub_zero] at h
  exact h

theorem one_mix_blind {b : ℝ} (hb : 0 ≤ b) (hu : b ≤ 1) :
    ∃ s t s' t' : Table, Eligible s ∧ Eligible t ∧ Eligible s' ∧ Eligible t' ∧
      mix b s t = mix b s' t' ∧ target s t = 31/128 ∧ target s' t' = 33/128 := by
  refine ⟨deck ((1-b)/2),deck (b/2),deck ((1+b)/2),deck (1-b/2),
    (eligible _).mpr ⟨by linarith,by linarith⟩,(eligible _).mpr ⟨by linarith,by linarith⟩,
    (eligible _).mpr ⟨by linarith,by linarith⟩,(eligible _).mpr ⟨by linarith,by linarith⟩,
    ?_,by rw [target_rate];ring,by rw [target_rate];ring⟩
  funext a c d q
  unfold mix
  conv_lhs => rw [deck_as_shift,deck_as_shift (b/2),change_row,change_row]
  conv_rhs => rw [deck_as_shift,deck_as_shift (1-b/2),change_row,change_row]
  ring

theorem no_single_reader {b : ℝ} (hb : 0 ≤ b) (hu : b ≤ 1) :
    ¬ ∃ decideBetter : Table → Prop,
      ∀ s t, Eligible s → Eligible t → (decideBetter (mix b s t) ↔ target s t < 1/4) := by
  rintro ⟨reader,ok⟩
  obtain ⟨s,t,u,v,hs,ht,hu',hv,h,a,z⟩ := one_mix_blind hb hu
  have yes := (ok s t hs ht).mpr (by rw [a];norm_num)
  rw [h] at yes
  have no := (ok u v hu' hv).mp yes
  linarith

#print axioms agrees
#print axioms reading
#print axioms level
#print axioms target_rate
#print axioms two_rates
#print axioms two_identify
#print axioms one_mix_blind
#print axioms no_single_reader
end Voter.Bench
