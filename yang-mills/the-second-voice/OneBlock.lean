import FullValue
/-! A full block is k = ceil (1/a) ticks, on the same finite lattice.
Its duration approaches one from above. -/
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

variable (z : ℕ → ∀ i, series i)

def block (i : ℕ × ℕ) (j n : ℕ) (c : ℝ) :=
  ∃ v ∈ Submodule.span ℂ ({chosen B z i j,chosen B z i n} : Set (series i)),
    v ≠ 0 ∧ ‖wait B i 1 v‖^2 ≤ c*‖v‖^2

def seriesTest (c : ℝ) :=
  ∃ᶠ j in atTop, ∃ᶠ n in atTop, j < n ∧ ∃ᶠ i in resolution, block B z i j n c

theorem tick (i : ℕ × ℕ) (v : series i) :
    ‖v‖^2-‖wait B i 1 v‖^2 ≤ (k (mesh A i):ℝ)*cost B i v := by
  have ha := B.spacing_pos (cell i)
  have sym := (ProbeBridge.symm_norm _ _ _ ha (B.physical (cell i))).1
  have h := LongClock.run (LongClock.returns (LongClock.trans B i) v ha
    (B.law (cell i))) 0 (2*k (mesh A i))
  have e : returnAt (LongClock.trans B i) v 0 = ‖v‖^2 := by
    rw [returnAt,pow_zero,one_apply_eq_self,norm_sq_eq_re_inner (𝕜:=ℂ)];rfl
  rw [LongClock.loss,Nat.zero_add,Nat.zero_add,TurnBack.twice _ _ sym,e,returnAt,pow_one,
    Nat.cast_mul,Nat.cast_ofNat] at h
  rw [wait,one_mul,cost_eq]
  linarith only [h]

theorem block_pays {c : ℝ} (i : ℕ × ℕ) {j n : ℕ} (pass : block B z i j n c) :
    can B z ((1-c)/(1+mesh A i)) i j n := by
  obtain ⟨v,mem,nz,drop⟩ := pass
  refine ⟨v,mem,nz,sub_nonpos.mpr ?_⟩
  have ha : 0 < mesh A i := B.spacing_pos _
  have l := tick B i v
  have count := Nat.ceil_lt_add_one (div_nonneg zero_le_one ha.le)
  have t := (show (k (mesh A i):ℝ)*mesh A i ≤ 1+mesh A i by
    have p := mul_le_mul_of_nonneg_right count.le ha.le
    rw [add_mul,div_mul_cancel₀ _ ha.ne',one_mul] at p
    exact p)
  change _ ≤ cost B i v
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right l ha.le,mul_le_mul_of_nonneg_right drop ha.le,
    mul_le_mul_of_nonneg_right t (show 0 ≤ cost B i v from sq_nonneg _)]

theorem forward (i : ℕ × ℕ) (v : series i) {c : ℝ}
    (nz : wait B i 1 v ≠ 0)
    (low : ‖wait B i 1 (wait B i 1 v)‖^2 ≤ c * ‖wait B i 1 v‖^2) :
    ‖wait B i 1 v‖^2 ≤ c * ‖v‖^2 := by
  have t := (Complex.re_le_norm (inner ℂ (wait B i 2 v) v)).trans
    (norm_inner_le_norm _ _)
  rw [twice_wait] at t
  rw [compose] at low
  have u := pow_le_pow_left₀ (sq_nonneg _) t 2
  rw [mul_pow] at u
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos (norm_pos_iff.mpr nz))
  linarith only [u,mul_le_mul_of_nonneg_right low (sq_nonneg ‖v‖)]

theorem blocked (i : ℕ × ℕ) {R e c : ℝ} (he : 0 < e) (space : c < R-2*e)
    {j n : ℕ} (l : Resembles B z i j R e) (r : Resembles B z i n R e)
    (apart : ‖inner ℂ (old B z i j) (old B z i n)‖ ≤
      1/2*‖old B z i j‖*‖old B z i n‖) :
    ¬ block B z i j n c := by
  rintro ⟨v,mem,nz,yes⟩
  obtain ⟨a,b,rfl⟩ := Submodule.mem_span_pair.mp mem
  let y := a • old B z i j + b • old B z i n
  have eq : wait B i 1 y = a • chosen B z i j + b • chosen B z i n := by
    unfold y; rw [map_add,map_smul,map_smul,reheated,reheated]
  rw [← eq] at nz yes
  have pos : 0 < ‖y‖ := norm_pos_iff.mpr fun zero => nz (by rw [zero,map_zero])
  have low := diagonal B i R (2*e) y
    (shared _ _ apart a b (err B i R) he l.2.le r.2.le)
  exact (mul_lt_mul_of_pos_right space (sq_pos_of_pos pos)).not_ge
    (low.trans (forward B i y nz yes))

#print axioms tick
#print axioms block_pays
#print axioms forward
#print axioms blocked
end SecondVoice
