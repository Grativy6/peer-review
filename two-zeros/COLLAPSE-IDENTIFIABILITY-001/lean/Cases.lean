import Controls

/-! Two-outcome checks. true denotes A and false denotes B.
The auxiliary penalty parameters are log divisors. -/
noncomputable section
open Real Finset
namespace Outcome.Pair

def pair (p l r : ℝ) (hp : 0 < p) (hu : p < 1) (hl : 1 ≤ l) (hr : 1 ≤ r) :
    Input Bool where
  p i := if i then p else 1-p
  cost i := if i then log l else log r
  hp := by intro i; cases i <;> simp <;> linarith
  hc := by intro i; cases i <;> simp [log_nonneg hl,log_nonneg hr]
  total := by simp

def A := pair (1/4) 1 12 (by norm_num) (by norm_num) le_rfl (by norm_num)
def B := pair (3/4) 6 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
def tie := pair (2/3) (44/9) (28/9) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
def rawPair (i : Bool) : ℝ := if i then 1/8 else 1/16

theorem same_raw :
    raw (1/4) A = rawPair ∧ raw (1/4) B = rawPair ∧ raw (1/4) tie = rawPair := by
  have h (x : Input Bool) (i : Bool) := factor (by norm_num : (0:ℝ) ≤ 1/4) x i
  refine ⟨?_, ?_, ?_⟩ <;> funext i <;> rw [h] <;> cases i <;>
    norm_num [A,B,tie,pair,rawPair,Real.exp_neg,Real.exp_log]

theorem visible (x : Input Bool) (h : raw (1/4) x = rawPair) :
    report (1/4) 0 x true = 2/3 ∧ report (1/4) 0 x false = 1/3 := by
  norm_num [report,mass,h,Fintype.sum_bool,rawPair]

theorem three_answers :
    best (1/4) A = {true} ∧ best (1/4) B = {false} ∧ best (1/4) tie = univ := by
  have mem (x : Input Bool) (hp : raw (1/4) x = rawPair) (i : Bool) :
      i ∈ best (1/4) x ↔
      (2/3) / x.p true ≤ report (1/4) 0 x i / x.p i ∧
      (1/3) / x.p false ≤ report (1/4) 0 x i / x.p i := by
    simp only [best,mem_filter,mem_univ,true_and,Bool.forall_bool,
      recover_order (1/4) 0 x le_rfl,(visible x hp).1,(visible x hp).2]
    exact and_comm
  obtain ⟨ha,hb,ht⟩ := same_raw
  refine ⟨?_, ?_, ?_⟩
  · ext i; rw [mem A ha]; cases i <;>
      simp only [(visible A ha).1,(visible A ha).2] <;> norm_num [A,pair]
  · ext i; rw [mem B hb]; cases i <;>
      simp only [(visible B hb).1,(visible B hb).2] <;> norm_num [B,pair]
  · ext i; rw [mem tie ht]; cases i <;>
      simp only [(visible tie ht).1,(visible tie ht).2] <;> norm_num [tie,pair]

theorem same_all (b : ℝ) :
    receipt (1/4) b A = receipt (1/4) b B ∧ receipt (1/4) b A = receipt (1/4) b tie :=
  ⟨receipt_eq _ _ _ _ (same_raw.1.trans same_raw.2.1.symm),
   receipt_eq _ _ _ _ (same_raw.1.trans same_raw.2.2.symm)⟩

theorem unequal_scores :
    report (1/4) 0 B true > report (1/4) 0 B false ∧
      loss (1/4) B false < loss (1/4) B true := by
  obtain ⟨l,r⟩ := visible B same_raw.2.1
  constructor
  · rw [l,r]; norm_num
  · rw [← not_le, recover_order (1/4) 0 B le_rfl,l,r]
    norm_num [B,pair]

theorem one_bit_fails (e b : ℝ) (he : 0 ≤ e) (tag : Input Bool → Bool)
    (dec : Record Bool → Bool → Finset Bool)
    (h : ∀ x, dec (receipt e b x) (tag x) = best e x) : False := by
  have hm := price he b tag dec h
  simp at hm

theorem seven_needed (e b : ℝ) (he : 0 ≤ e) (tag : Input (Fin 3) → Fin 6)
    (dec : Record (Fin 3) → Fin 6 → Finset (Fin 3))
    (h : ∀ x, dec (receipt e b x) (tag x) = best e x) : False := by
  have hm := price he b tag dec h
  norm_num at hm

theorem double_splits :
    report (1/4) 0 (twice A) true = 24/25 ∧
    report (1/4) 0 (twice B) true = 2/5 := by
  have h (x : Input Bool) (i : Bool) : raw (1/4) (twice x) i =
      raw (1/4) x i * exp (-x.cost i) := by
    rw [factor (by norm_num : (0:ℝ) ≤ 1/4), factor (by norm_num : (0:ℝ) ≤ 1/4)]
    change x.p i*(x.p i+1/4)*exp (-(2*x.cost i)) = _
    rw [show -(2*x.cost i) = -x.cost i + -x.cost i by ring, Real.exp_add]
    ring
  simp only [report,mass,Fintype.sum_bool,h,same_raw.1,same_raw.2.1]
  norm_num [A,B,pair,rawPair,Real.exp_neg,Real.exp_log]

/-- The positive offset makes the first report useful too.
In the mirrored world we swap the labels. -/
def blind : Input Bool where
  p := A.p
  cost i := if i then 0 else log 6 / 2
  hp := A.hp
  total := A.total
  hc := by
    intro i
    split
    · exact le_rfl
    · exact div_nonneg (Real.log_nonneg (by norm_num)) (by norm_num)
def mirror : Input Bool where
  p i := blind.p (!i)
  cost i := blind.cost (!i)
  hp _ := blind.hp _
  total := by simp [blind,A,pair]
  hc _ := blind.hc _

theorem second_alone :
    raw (1/4) (twice blind) = raw (1/4) (twice mirror) ∧
    loss (1/4) blind true < loss (1/4) blind false ∧
    loss (1/4) mirror false < loss (1/4) mirror true := by
  have h (x : Input Bool) (i : Bool) := factor (by norm_num : (0:ℝ) ≤ 1/4) x i
  have k : loss (1/4) blind true < loss (1/4) blind false := by
    have hl := (Real.log_lt_log_iff (by norm_num : (0:ℝ)<4) (by norm_num : (0:ℝ)<6)).mpr
      (by norm_num : (4:ℝ)<6)
    rw [show (4:ℝ) = 2*2 by norm_num,Real.log_mul (by norm_num) (by norm_num)] at hl
    norm_num [loss,blind,A,pair]
    rw [Real.log_div (by norm_num) (by norm_num),Real.log_one]
    linarith
  refine ⟨?_,k,k⟩
  funext i
  rw [h,h]
  have h6 : 2*(log 6 / 2) = log 6 := by ring
  cases i <;> norm_num [twice,mirror,blind,A,pair,h6,Real.exp_neg,Real.exp_log]

#print axioms same_raw
#print axioms three_answers
#print axioms same_all
#print axioms unequal_scores
#print axioms one_bit_fails
#print axioms seven_needed
#print axioms double_splits
#print axioms second_alone
end Outcome.Pair
