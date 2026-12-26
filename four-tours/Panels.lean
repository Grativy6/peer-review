import FiveBins
import Mathlib.Data.Finset.Sort

/-! The input to this proof is either integer vector of power sums.
The correspondence with the rounded display is checked separately. -/
namespace GridCheck

open Finset
abbrev Batch := Fin 200 → Word

def raw (v : Batch) (k : ℕ) : ℤ := ∑ i, X (v i)^k

structure Fits (s : Sums) (v : Batch) : Prop where
  one : raw v 1=s.s1
  two : raw v 2=s.s2
  three : raw v 3=s.s3
  four : raw v 4=s.s4

variable {v : Batch} {s : Sums} {a b c d e : ℤ}

private theorem integral (fits : Fits s v)
    (covered : ∀ i, X (v i) = a ∨ X (v i) = b ∨ X (v i) = c ∨ X (v i) = d ∨ X (v i) = e) :
    possible s a b c d e=true := by
  have eq : total s b c d e = ∑ i, poly b c d e (X (v i)) := by
    unfold total
    rw [←fits.four,←fits.three,←fits.two,←fits.one,
      show b*c*d*e*200 = ∑ _ : Fin 200, b*c*d*e by simp;ring]
    simp only [raw,mul_sum,←sum_sub_distrib,←sum_add_distrib]
    exact sum_congr rfl fun i _ => by unfold poly;ring
  let k := (univ.filter (fun i => X (v i)=a)).card
  have exact_count : total s b c d e = (k:ℤ) * poly b c d e a := by
    rw [eq]
    have replace : (k:ℤ)*poly b c d e a =
        ∑ i : Fin 200, if X (v i)=a then poly b c d e a else 0 := by
      rw [←sum_filter,sum_const,nsmul_eq_mul]
    rw [replace]
    apply sum_congr rfl
    intro i _
    split
    · next hit => rw [hit]
    next no =>
      rcases (covered i).resolve_left no with h|h|h|h <;> simp [poly,h]
  rw [possible,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq,exact_count]
  exact ⟨Int.dvd_iff_emod_eq_zero.mp (dvd_mul_left _ _),
    by rw [mul_assoc,←pow_two]; positivity⟩

theorem distinct_bins (data : s=panelA ∨ s=panelB) (fits : Fits s v) :
    6 ≤ (univ.image (fun i => (v i).card)).card := by
  by_contra! small
  have bound : univ.image (fun i => (v i).card) ⊆ range 25 := by
    intro y hy
    obtain ⟨i,_,rfl⟩ := mem_image.mp hy
    have le := card_le_univ (v i)
    rw [Fintype.card_fin] at le
    exact mem_range.mpr (by omega)
  obtain ⟨k,sub,top,count⟩ := exists_subsuperset_card_eq bound (by omega : _≤5) (by simp)
  let f : Fin 5 ↪o ℕ := k.orderEmbOfFin count
  have cap : f 4≤24 := Nat.le_of_lt_succ (mem_range.mp (top (k.orderEmbOfFin_mem count 4)))
  have bad := all_rejected data (f.strictMono (by decide : (0:Fin 5)<1))
    (f.strictMono (by decide : (1:Fin 5)<2)) (f.strictMono (by decide : (2:Fin 5)<3))
    (f.strictMono (by decide : (3:Fin 5)<4)) cap
  let z (i : Fin 5) := (f i:ℤ)-12
  have covered (i : Fin 200) :
      X (v i)=z 0 ∨ X (v i)=z 1 ∨ X (v i)=z 2 ∨ X (v i)=z 3 ∨ X (v i)=z 4 := by
    have mem : (v i).card ∈ k := sub (mem_image.mpr ⟨i,mem_univ _,rfl⟩)
    have seen : (v i).card ∈ univ.image f := by
      unfold f
      rw [image_orderEmbOfFin_univ]
      exact mem
    obtain ⟨j,_,eq⟩ := mem_image.mp seen
    have same : X (v i)=z j := by unfold X z;rw [eq]
    fin_cases j
    · exact .inl same
    · exact .inr (.inl same)
    · exact .inr (.inr (.inl same))
    · exact .inr (.inr (.inr (.inl same)))
    · exact .inr (.inr (.inr (.inr same)))
  have b0 : possible s (z 0) (z 1) (z 2) (z 3) (z 4)=true := integral fits covered
  have b1 : possible s (z 1) (z 0) (z 2) (z 3) (z 4)=true :=
    integral fits fun i => by rcases covered i with h|h|h|h|h <;> simp [h]
  have b2 : possible s (z 2) (z 0) (z 1) (z 3) (z 4)=true :=
    integral fits fun i => by rcases covered i with h|h|h|h|h <;> simp [h]
  change reject s (z 0) (z 1) (z 2) (z 3) (z 4)=true at bad
  simp [reject,b0,b1,b2] at bad

theorem six_required (data : s=panelA ∨ s=panelB) (fits : Fits s v) :
    6 ≤ (univ.image v).card := by
  have min := distinct_bins data fits
  have collapse : ((univ.image v).image card) = univ.image (fun i => (v i).card) := by
    rw [image_image];rfl
  rw [←collapse] at min
  exact min.trans card_image_le

def exampleA (i : Fin 200) : Word := initial (
  if i.val < 1 then 3 else if i.val < 40 then 9 else if i.val < 47 then 10 else
  if i.val < 159 then 12 else if i.val < 161 then 14 else 16)

def exampleB (i : Fin 200) : Word := initial (
  if i.val < 2 then 5 else if i.val < 46 then 9 else if i.val < 76 then 11 else
  if i.val < 119 then 12 else if i.val < 170 then 13 else 16)

theorem six_attained :
    (Fits panelA exampleA ∧ (univ.image exampleA).card=6) ∧
    (Fits panelB exampleB ∧ (univ.image exampleB).card=6) := by
  refine ⟨⟨⟨?_,?_,?_,?_⟩,?_⟩,⟨⟨?_,?_,?_,?_⟩,?_⟩⟩ <;> decide +kernel

end GridCheck
