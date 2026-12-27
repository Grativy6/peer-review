import Readings

noncomputable section
open Real Finset
namespace Outcome
variable {I : Type} [Fintype I]

/-- A positive target shape v. d gives the desired loss ordering, not
an observed datum. All penalties are nonnegative. -/
theorem realize_order (v d : I → ℝ) (hv : ∀ i, 0 < v i) (hs : ∑ i, v i = 1)
    (hd : ∀ i, 1 ≤ d i ∧ d i ≤ 2) {e t : ℝ}
    (he : 0 ≤ e) (ht : 0 < t) (hsmall : ∀ i, 4*t ≤ v i) :
    ∃ x : Input I, raw e x = (fun i => t * v i) ∧
      ∀ i j, loss e x i ≤ loss e x j ↔ d i ≤ d j := by
  let z := ∑ i, d i * v i
  have hdl (i) := (hd i).1
  have hdpos (i) : 0 < d i := lt_of_lt_of_le zero_lt_one (hdl i)
  have hlow (i) : v i ≤ d i * v i :=
    le_mul_of_one_le_left (hv i).le (hdl i)
  have h1 : 1 ≤ z := by
    rw [← hs]
    exact sum_le_sum fun i _ => hlow i
  have h2 : z ≤ 2 := by
    calc
      z ≤ ∑ i, 2*v i := sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hd i).2 (hv i).le
      _ = 2 := by rw [← mul_sum,hs,mul_one]
  have hz : 0 < z := zero_lt_one.trans_le h1
  let p := fun i => d i * v i / z
  let w := fun i => t * z / d i
  have hp (i) : 0 < p i := div_pos (mul_pos (hdpos i) (hv i)) hz
  have hw (i) : 0 < w i := div_pos (mul_pos ht hz) (hdpos i)
  have htotal : ∑ i, p i = 1 := by
    simp only [p, div_eq_mul_inv, ← sum_mul]
    exact mul_inv_cancel₀ hz.ne'
  have hcap (i) : w i ≤ p i + e := by
    have lo : v i / 2 ≤ p i := by
      apply (le_div_iff₀ hz).mpr
      nlinarith [hlow i, mul_le_mul_of_nonneg_right h2 (hv i).le]
    have hi : w i ≤ 2*t := by
      apply (div_le_iff₀ (hdpos i)).mpr
      nlinarith [mul_le_mul_of_nonneg_left h2 ht.le, mul_le_mul_of_nonneg_left (hdl i) ht.le]
    linarith [hsmall i]
  let D := fun i => log (p i+e) - log (w i)
  have hcost (i) : 0 ≤ D i := sub_nonneg.mpr (Real.log_le_log (hw i) (hcap i))
  let x : Input I := ⟨p,D,hp,htotal,hcost⟩
  have hf (i) : loss e x i = -log (w i) := by
    change -log (p i+e)+(log (p i+e)-log (w i)) = _
    ring
  refine ⟨x,?_,?_⟩
  · funext i
    rw [raw,hf,neg_neg,Real.exp_log (hw i)]
    change d i * v i / z * (t*z/d i) = t*v i
    have h := hdpos i
    field_simp
  · intro i j
    rw [hf,hf,neg_le_neg_iff,Real.log_le_log_iff (hw j) (hw i)]
    exact (div_le_div_iff₀ (hdpos j) (hdpos i)).trans
      (mul_le_mul_iff_right₀ (mul_pos ht hz))

theorem realize_set (v : I → ℝ) (hv : ∀ i, 0 < v i) (hs : ∑ i, v i = 1)
    {e t : ℝ} (he : 0 ≤ e) (ht : 0 < t) (hsmall : ∀ i, 4*t ≤ v i)
    (S : Finset I) (hS : S.Nonempty) :
    ∃ x : Input I, raw e x = (fun i => t*v i) ∧ best e x = S := by
  classical
  let d := fun i => if i ∈ S then (1:ℝ) else 2
  have hd : ∀ i, 1 ≤ d i ∧ d i ≤ 2 := by
    intro i
    unfold d
    split <;> norm_num
  obtain ⟨x,hx,ord⟩ := realize_order v d hv hs hd he ht hsmall
  refine ⟨x,hx,?_⟩
  ext i
  simp only [best,mem_filter,mem_univ,true_and,ord]
  obtain ⟨j,hj⟩ := hS
  constructor
  · intro h
    by_contra hn
    have hh := h j
    norm_num [d,hn,hj] at hh
  · intro hi k
    rw [show d i = 1 from if_pos hi]
    exact (hd k).1

open scoped Classical
abbrev Answers (I : Type) [Fintype I] := {s : Finset I // s ≠ ∅}

/-- All nonempty minimizer sets, simultaneously on one receipt.
The receipt also includes the complete vector BEFORE normalization. -/
theorem common_receipt (v : I → ℝ) (hv : ∀ i, 0 < v i) (hs : ∑ i, v i = 1)
    {e t : ℝ} (he : 0 ≤ e) (ht : 0 < t) (hsmall : ∀ i, 4*t ≤ v i) :
    ∃ cases : Answers I → Input I,
      (∀ S, best e (cases S) = S.val) ∧
      (∀ S, raw e (cases S) = fun i => t*v i) ∧
      (∀ b S T, receipt e b (cases S) = receipt e b (cases T)) := by
  have ex (S : Answers I) := realize_set v hv hs he ht hsmall S.val (nonempty_iff_ne_empty.mpr S.property)
  choose cases hraw hbest using ex
  exact ⟨cases,hbest,hraw,fun b S T => receipt_eq _ _ _ _ ((hraw S).trans (hraw T).symm)⟩

theorem count_answers :
    Fintype.card (Answers I) = 2 ^ Fintype.card I - 1 := by
  classical
  change Fintype.card {s : Finset I // ¬ s = ∅} = _
  rw [Fintype.card_subtype_compl (fun s : Finset I => s = ∅), Fintype.card_finset]
  simp

abbrev Record (I : Type) := (I → ℝ) × ℝ × (I → ℝ) × (I → ℝ)

variable [Nonempty I]

/-- The price is a number of labels. No assumption about how a label is computed. -/
theorem price {B : Type} [Fintype B] {e : ℝ} (he : 0 ≤ e) (b : ℝ)
    (side : Input I → B) (dec : Record I → B → Finset I)
    (ok : ∀ x, dec (receipt e b x) (side x) = best e x) :
    2 ^ Fintype.card I - 1 ≤ Fintype.card B := by
  let n := (Fintype.card I : ℝ)
  have hn : 0 < n := by unfold n; exact_mod_cast (Fintype.card_pos (α := I))
  let v := fun _ : I => 1/n
  have hv : ∀ i, 0 < v i := fun _ => one_div_pos.mpr hn
  have hs : ∑ i, v i = 1 := by
    rw [sum_const,card_univ,nsmul_eq_mul]
    exact mul_div_cancel₀ _ hn.ne'
  have ht : 0 < 1/n/4 := by positivity
  have hsmall : ∀ i, 4*(1/n/4) ≤ v i := by intro i; unfold v; linarith
  obtain ⟨cases,hbest,_,same⟩ := common_receipt v hv hs he ht hsmall
  have inj : Function.Injective (fun S => side (cases S)) := by
    intro S T eq
    change side (cases S) = side (cases T) at eq
    have h := ok (cases S)
    rw [same b S T,eq,ok,hbest,hbest] at h
    exact Subtype.ext h.symm
  rw [← count_answers]
  exact Fintype.card_le_of_injective _ inj

theorem optimal (e b : ℝ) :
    ∃ (side : Input I → Answers I) (dec : Record I → Answers I → Finset I),
      ∀ x, dec (receipt e b x) (side x) = best e x :=
  ⟨fun x => ⟨best e x, nonempty_iff_ne_empty.mp (nonempty_answer e x)⟩,fun _ u => u.val,fun _ => rfl⟩

theorem no_reader {e : ℝ} (he : 0 ≤ e) (b : ℝ) :
    ¬ ∃ dec : Record Bool → Finset Bool, ∀ x, dec (receipt e b x) = best e x := by
  rintro ⟨dec,h⟩
  have bad := price he b (fun _ : Input Bool => ()) (fun z _ => dec z) h
  simp at bad

#print axioms realize_order
#print axioms realize_set
#print axioms common_receipt
#print axioms count_answers
#print axioms price
#print axioms optimal
#print axioms no_reader
end Outcome
