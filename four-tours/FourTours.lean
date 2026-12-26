import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
A model for the 24 choices on a 3 by 50 grid. The article proves
the graph-to-word bijection separately. Here a word is the set of
positions with a retained top edge. The measured sum is 25 + its size.
-/
noncomputable section
namespace GridCheck

open Finset

abbrev Word := Finset (Fin 24)
def N : ℕ := 16777216
def X (w : Word) : ℤ := (w.card : ℤ) - 12
def uniform (_ : Word) : ℝ := 1 / N

def moment (p : Word → ℝ) (j : ℕ) := ∑ w, p w * (X w : ℝ)^j

structure Pass (p : Word → ℝ) : Prop where
  nonneg : ∀ w, 0 ≤ p w
  mass : ∑ w, p w = 1
  one : moment p 1 = 0
  two : moment p 2 = 6
  three : moment p 3 = 0
  four : moment p 4 = 105

theorem count : Fintype.card Word = N := by
  rw [Fintype.card_finset,Fintype.card_fin,N]
  decide

theorem range_X (w : Word) : -12 ≤ X w ∧ X w ≤ 12 := by
  have a := card_le_univ w
  rw [Fintype.card_fin] at a
  unfold X
  omega

/-- A binomial row evaluated without expanding the power set. -/
private def walk (j : ℕ) : ℕ → ℕ → ℕ → ℤ
  | 0,_,_ => 0
  | k+1,i,c => c*((i:ℤ)-12)^j + walk j k (i+1) (c*(24-i)/(i+1))

private theorem row (j k i : ℕ) :
    walk j k i (Nat.choose 24 i) =
      ∑ h ∈ range k, ((Nat.choose 24 (i+h)):ℤ)*((i:ℤ)+h-12)^j := by
  induction k generalizing i with
  | zero => simp [walk]
  | succ k ih =>
    rw [walk,←Nat.choose_succ_right_eq,Nat.mul_div_cancel _ (Nat.succ_pos _),
      ih,sum_range_succ']
    simp only [Nat.cast_zero,add_zero,Nat.cast_add,Nat.cast_one]
    rw [add_comm]
    apply congrArg (· + _)
    exact sum_congr rfl fun h _ => by
      rw [show i+1+h=i+(h+1) by omega]
      rw [show (i:ℤ)+1+h=i+(h+1) by ring]

private theorem uniform_moment (j : ℕ) :
    moment uniform j = (1/(N:ℝ)) * walk j 25 0 1 := by
  have sum : (∑ w : Word, (X w)^j) = walk j 25 0 1 := by
    have bin := sum_powerset_apply_card (fun i => ((i:ℤ)-12)^j) (x:=(univ : Finset (Fin 24)))
    rw [powerset_univ,card_univ,Fintype.card_fin] at bin
    unfold X
    rw [bin]
    simpa only [Nat.choose_zero_right,Nat.zero_add,Nat.cast_zero,zero_add,nsmul_eq_mul] using
      (row j 25 0).symm
  rw [←sum,Int.cast_sum]
  simp only [moment,uniform,Int.cast_pow,mul_sum]

theorem fair : Pass uniform := by
  have nums : walk 1 25 0 1=0 ∧ walk 2 25 0 1=100663296 ∧
      walk 3 25 0 1=0 ∧ walk 4 25 0 1=1761607680 := by decide +kernel
  obtain ⟨a,b,c,d⟩ := nums
  constructor
  · intro w;unfold uniform N;positivity
  · rw [show (∑ w : Word, uniform w) = (Fintype.card Word:ℝ)*(1/N) by
          simp [uniform,nsmul_eq_mul],count]
    norm_num [N]
  · rw [uniform_moment,a];norm_num
  · rw [uniform_moment,b];norm_num [N]
  · rw [uniform_moment,c];norm_num
  · rw [uniform_moment,d];norm_num [N]

def initial (k : ℕ) : Word := univ.filter fun i : Fin 24 => i.val < k

def spike (k c : ℕ) (w : Word) : ℝ :=
  if w=initial k then (c:ℝ)/2240 else 0

def four (w : Word) := spike 3 8 w + spike 9 735 w + spike 13 1302 w + spike 17 195 w

def chosen : Finset Word := {initial 3,initial 9,initial 13,initial 17}

theorem size_chosen : chosen.card = 4 := by decide +kernel

theorem pays (f : Word → ℝ) :
    (∑ w, four w * f w) =
    8/2240*f (initial 3) + 735/2240*f (initial 9) +
      1302/2240*f (initial 13) + 195/2240*f (initial 17) := by
  simp [four,spike,add_mul,sum_add_distrib,ite_mul]

theorem counterfeit : Pass four := by
  have points : X (initial 3)= -9 ∧ X (initial 9)= -3 ∧ X (initial 13)=1 ∧
      X (initial 17)=5 := by decide +kernel
  obtain ⟨a,b,c,d⟩ := points
  constructor
  · intro w
    have pos (k m : ℕ) : 0 ≤ spike k m w := by
      unfold spike;split <;> positivity
    exact add_nonneg (add_nonneg (add_nonneg (pos _ _) (pos _ _)) (pos _ _)) (pos _ _)
  · have h := pays (fun _ => 1)
    norm_num at h
    exact h
  all_goals unfold moment;rw [pays,a,b,c,d];norm_num

theorem same_statistics (j : ℕ) (le : j≤4) : moment four j = moment uniform j := by
  have h := counterfeit
  have g := fair
  rcases (show j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 by omega) with rfl|rfl|rfl|rfl|rfl
  · simp [moment,h.mass,g.mass]
  · rw [h.one,g.one]
  · rw [h.two,g.two]
  · rw [h.three,g.three]
  · rw [h.four,g.four]

theorem concentrated : ∑ w ∈ chosen, four w = 1 := by
  have eq : ∑ w ∈ chosen, four w = ∑ w, four w := by
    apply sum_subset (subset_univ _)
    intro w _ outside
    simp only [chosen,mem_insert,mem_singleton,not_or] at outside
    simp [four,spike,outside.1,outside.2.1,outside.2.2.1,outside.2.2.2]
  exact eq.trans counterfeit.mass

end GridCheck
