import FourTours

/-! Even the full count distribution together with every 22-position
marginal does not determine the law. With every 23-position marginal,
the probability of the empty word alone finishes the reconstruction. -/
noncomputable section
namespace GridCheck.Visibility

open Finset

def bit (w : Word) (i : Fin 24) : ℝ := if i ∈ w then 1 else 0
def slope (w : Word) := bit w 0 - bit w 23
def delta (w : Word) := (-1:ℝ)^w.card * slope w
def biased (w : Word) := (1 + delta w)/N

theorem nonneg (w : Word) : 0 ≤ biased w := by
  have b : |slope w| ≤ 1 := by
    unfold slope bit
    split_ifs <;> norm_num
  have a : |delta w| ≤ 1 := by simpa [delta,abs_mul] using b
  exact div_nonneg (by linarith only [(abs_le.mp a).1]) (by positivity)

private def flipEnds := (Equiv.swap (0:Fin 24) 23).finsetCongr

private theorem swap (w : Word) : (flipEnds w).card=w.card ∧ delta (flipEnds w) = -delta w := by
  change (w.map (Equiv.swap 0 23).toEmbedding).card = w.card ∧
    delta (w.map (Equiv.swap 0 23).toEmbedding) = -delta w
  refine ⟨card_map _,?_⟩
  have inv : (Equiv.swap (0:Fin 24) 23).symm = Equiv.swap 0 23 := rfl
  simp only [delta,slope,bit,card_map,mem_map_equiv,inv,
    Equiv.swap_apply_left,Equiv.swap_apply_right]
  ring

/-- Equality for any statistic depending only on the number of top edges. -/
theorem histogram (f : ℕ → ℝ) :
    ∑ w : Word, biased w * f w.card = ∑ w : Word, uniform w * f w.card := by
  have zero : ∑ w : Word, delta w * f w.card = 0 := by
    have same : (∑ w : Word, delta w * f w.card) = ∑ w : Word, -(delta w * f w.card) := by
      apply Fintype.sum_equiv flipEnds
      intro w
      rw [(swap w).1,(swap w).2]
      ring
    rw [sum_neg_distrib] at same
    linarith
  calc
    _ = (∑ w : Word, uniform w * f w.card) + (∑ w : Word, delta w * f w.card) / N := by
      rw [div_eq_mul_inv,sum_mul,←sum_add_distrib]
      apply sum_congr rfl
      intro w _
      unfold biased uniform
      ring
    _ = _ := by rw [zero,zero_div,add_zero]

theorem normalized : ∑ w : Word, biased w = 1 := by
  simpa only [mul_one,fair.mass] using histogram (fun _ => 1)

private theorem bit_add {w : Word} {i : Fin 24} (h : i ∉ w) (k : Fin 24) :
    bit (insert i w) k = bit w k + bit {i} k := by
  by_cases e : k=i
  · subst k;simp [bit,h]
  · simp [bit,e]

private theorem slope_add {w : Word} {i : Fin 24} (h : i ∉ w) :
    slope (insert i w) = slope w + slope {i} := by
  rw [slope, bit_add h, bit_add h, slope, slope]
  ring

/-- The 22 visible decisions fix a face with four completions. -/
theorem face (w : Word) (i j : Fin 24) (ne : i≠j) (hi : i ∉ w) (hj : j ∉ w) :
    biased w + biased (insert i w) + biased (insert j w) +
      biased (insert i (insert j w)) = 4/(N:ℝ) := by
  have out : i ∉ insert j w := by simp [ne,hi]
  simp only [biased,delta,card_insert_of_notMem hi,card_insert_of_notMem hj,
    card_insert_of_notMem out,slope_add hi,slope_add hj,slope_add out,pow_succ]
  ring

theorem lost : biased {0}=0 ∧ biased {23}=2/(N:ℝ) := by
  norm_num [biased,delta,slope,bit, show (23:Fin 24)≠0 by decide, show (0:Fin 24)≠23 by decide]

/-- The 23 visible decisions fix an edge with two completions.
Knowing the empty bin fixes one vertex and then every neighbor. -/
theorem recover {q : Word → ℝ} (base : q ∅=1/(N:ℝ))
    (edge : ∀ (w : Word) (i : Fin 24), i∉w → q w+q (insert i w)=2/(N:ℝ)) :
    q=uniform := by
  funext w
  unfold uniform
  induction w using Finset.induction_on with
  | empty => exact base
  | @insert i w hi ih =>
    have a := edge w i hi
    rw [ih,div_eq_mul_inv,div_eq_mul_inv] at a
    rw [div_eq_mul_inv]
    linarith

end GridCheck.Visibility
