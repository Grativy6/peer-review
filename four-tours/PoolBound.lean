import Pivots

/-! Two separate batches, with opposite column conventions. The second
panel displays the complement. We bound distinct words in the union. -/
namespace GridCheck.Pool

open Finset
variable {v u : Batch} {s : Sums} {a b c d e f : ℤ}

def num (v : Batch) (f : ℤ) := (univ.filter fun i => X (v i)=f).card

private theorem allowed (h : Fits s v)
    (cover : ∀ i, X (v i)=f ∨ X (v i)=a ∨ X (v i)=b ∨ X (v i)=c ∨ X (v i)=d ∨ X (v i)=e) :
    permit s (num v f) f a b c d e=true := by
  have eq : total s b c d e = ∑ i, poly b c d e (X (v i)) := by
    unfold total
    rw [←h.four,←h.three,←h.two,←h.one,
      show b*c*d*e*200 = ∑ _ : Fin 200, b*c*d*e by simp;ring]
    simp only [raw,mul_sum,←sum_sub_distrib,←sum_add_distrib]
    exact sum_congr rfl fun i _ => by unfold poly;ring
  let k := (univ.filter (fun i => X (v i)≠f ∧ X (v i)=a)).card
  have split : total s b c d e =
      (num v f:ℤ) * poly b c d e f + (k:ℤ) * poly b c d e a := by
    rw [eq]
    simp only [k,num,←nsmul_eq_mul,←sum_const, sum_filter,←sum_add_distrib]
    apply sum_congr rfl
    intro i _
    by_cases first : X (v i)=f
    · simp [first]
    by_cases second : X (v i)=a
    · rw [if_neg first,if_pos (And.intro first second),zero_add,second]
    have rest := ((cover i).resolve_left first).resolve_left second
    simp only [if_neg first,if_neg (show ¬(X (v i)≠f ∧ X (v i)=a) by simp [second]),zero_add]
    rcases rest with z|z|z|z <;> simp [poly,z]
  rw [permit,split,add_sub_cancel_left, Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq]
  exact ⟨Int.dvd_iff_emod_eq_zero.mp (dvd_mul_left _ _),
    by rw [mul_assoc,←pow_two];positivity⟩

private theorem cap (h : Fits s v) (upper : s.s4≤19848) (nf : f≠0) :
    num v f ≤ 19848/f.natAbs^4 := by
  have bound : (num v f:ℤ)*f^4 ≤ 19848 := by
    rw [num,←nsmul_eq_mul,←sum_const]
    apply le_trans _ (h.four.le.trans upper)
    unfold raw
    have lift := sum_le_sum_of_subset_of_nonneg (s:=univ.filter (fun i => X (v i)=f))
      (subset_univ _) (f:=fun i => X (v i)^4) (fun _ _ _ => by positivity)
    apply le_trans _ lift
    exact sum_le_sum (fun i hi => by rw [(mem_filter.mp hi).2])
  apply (Nat.le_div_iff_mul_le (pow_pos (Int.natAbs_pos.mpr nf) _)).mpr
  have small : ((num v f:ℤ)*f^4).natAbs ≤ 19848 := by
    have := Int.natAbs_of_nonneg (show 0 ≤ (num v f:ℤ)*f^4 by positivity)
    omega
  rwa [Int.natAbs_mul,Int.natAbs_natCast,Int.natAbs_pow] at small

private theorem accepts (h : Fits s v) (upper : s.s4≤19848) (nf : f≠0)
    (used : ∃ i, X (v i)=f)
    (cover : ∀ i, X (v i)=a ∨ X (v i)=b ∨ X (v i)=c ∨ X (v i)=d ∨ X (v i)=e ∨ X (v i)=f) :
    test s a b c d e f=true := by
  obtain ⟨i,eq⟩ := used
  have pos : 0 < num v f := card_pos.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,eq⟩⟩
  have low := cap h upper nf
  apply List.any_eq_true.mpr
  refine ⟨num v f-1,List.mem_range.mpr (by omega),?_⟩
  simp only [Nat.sub_add_cancel pos,Bool.and_eq_true]
  refine ⟨⟨⟨⟨?_,?_⟩,?_⟩,?_⟩,?_⟩
  all_goals
    apply allowed h
    intro j
    rcases cover j with hit|hit|hit|hit|hit|hit <;> simp [hit]

def flip (v : Batch) : Batch := fun i => (v i)ᶜ

theorem flip_X (w : Word) : X wᶜ = -X w := by
  have le := card_le_univ w
  rw [Fintype.card_fin] at le
  rw [X,card_compl,Fintype.card_fin,X]
  omega

theorem reverse_panel (h : Fits panelB (flip v)) : Fits mirror v := by
  obtain ⟨a,b,c,d⟩ := h
  have eq₁ (x : ℤ) : (-x)^1 = -(x^1) := by ring
  have eq₂ (x : ℤ) : (-x)^2 = x^2 := by ring
  have eq₃ (x : ℤ) : (-x)^3 = -(x^3) := by ring
  have eq₄ (x : ℤ) : (-x)^4 = x^4 := by ring
  simp only [raw,flip,flip_X,eq₁,eq₂,eq₃,eq₄,sum_neg_distrib,panelB] at a b c d
  refine ⟨?_,b,?_,d⟩ <;> simp only [raw,mirror] <;> omega

private def usedBins (v : Batch) := univ.image (fun i => pos (v i).card)

private theorem at_least (h : Fits s v) (data : s=panelA ∨ s=panelB) :
    6 ≤ (usedBins v).card := by
  let C := univ.image (fun i => (v i).card)
  have lift : usedBins v = C.image pos := by
    unfold C usedBins
    rw [image_image];rfl
  have inject : Set.InjOn pos (C : Set ℕ) := by
    have bound : ∀ z ∈ C, z≤24 := by
      intro z hz
      obtain ⟨i,_,rfl⟩ := mem_image.mp hz
      simpa using card_le_univ (v i)
    intro i hi j hj eq
    have a := (inverse (bound i hi)).2
    have b := (inverse (bound j hj)).2
    rw [eq] at a
    omega
  rw [lift,card_image_iff.mpr inject]
  exact distinct_bins data h

private theorem all_used (a : Fits panelA u) (b : Fits panelB (flip v))
    (small : (univ.image u ∪ univ.image v).card≤6) :
    (usedBins u).card=6 ∧ usedBins u=usedBins v := by
  have low := at_least a (.inl rfl)
  have more : 6 ≤ (usedBins v).card := by
    have distinct := distinct_bins (.inr rfl) b
    let g (i : ℕ) := (12 - val i).toNat
    have cover : univ.image (fun i => ((flip v) i).card) = (usedBins v).image g := by
      unfold usedBins
      rw [image_image]
      apply image_congr
      intro i _
      have bound : (v i).card≤24 := by simpa using card_le_univ (v i)
      simp only [flip,card_compl,Fintype.card_fin,Function.comp_apply,g,(inverse bound).2]
      omega
    rw [cover] at distinct
    exact distinct.trans card_image_le
  let both := (univ.image u ∪ univ.image v).image (fun w : Word => pos w.card)
  have le : both.card ≤ 6 := card_image_le.trans small
  have l : usedBins u ⊆ both := by
    intro x hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    exact mem_image.mpr ⟨u i,mem_union_left _ (mem_image_of_mem _ (mem_univ i)),rfl⟩
  have r : usedBins v ⊆ both := by
    intro x hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    exact mem_image.mpr ⟨v i,mem_union_right _ (mem_image_of_mem _ (mem_univ i)),rfl⟩
  exact ⟨((card_le_card l).trans le).antisymm low,
    (eq_of_subset_of_card_le l (le.trans low)).trans (eq_of_subset_of_card_le r (le.trans more)).symm⟩

theorem seven_required (a : Fits panelA u) (b : Fits panelB (flip v)) :
    7 ≤ (univ.image u ∪ univ.image v).card := by
  by_contra! few
  obtain ⟨size,same⟩ := all_used a b (by omega)
  let g : Fin 6 ↪o ℕ := (usedBins u).orderEmbOfFin size
  let z (i : Fin 6) := val (g i)
  have get (w : Batch) (eq : usedBins u=usedBins w) (j : Fin 200) :
      ∃ i, X (w j)=z i := by
    have mem : pos (w j).card ∈ usedBins u := by
      rw [eq];exact mem_image_of_mem (fun i => pos (w i).card) (mem_univ j)
    have seen : pos (w j).card ∈ univ.image g := by
      unfold g
      rw [image_orderEmbOfFin_univ]
      exact mem
    obtain ⟨i,_,e⟩ := mem_image.mp seen
    have top : (w j).card≤24 := by simpa using card_le_univ (w j)
    exact ⟨i,by unfold X z;rw [e,(inverse top).2]⟩
  have reach (w : Batch) (eq : usedBins u=usedBins w) :
      ∃ j, X (w j)=z 5 := by
    have mem : g 5 ∈ usedBins w := eq ▸ (usedBins u).orderEmbOfFin_mem size 5
    obtain ⟨i,_,e⟩ := mem_image.mp mem
    have top : (w i).card≤24 := by simpa using card_le_univ (w i)
    exact ⟨i, by unfold z X;rw [←e,(inverse top).2]⟩
  have cover (w : Batch) (eq : usedBins u=usedBins w) (j : Fin 200) :
      X (w j)=z 0 ∨ X (w j)=z 1 ∨ X (w j)=z 2 ∨ X (w j)=z 3 ∨ X (w j)=z 4 ∨ X (w j)=z 5 := by
    obtain ⟨i,e⟩ := get w eq j
    fin_cases i
    · exact .inl e
    · exact .inr (.inl e)
    · exact .inr (.inr (.inl e))
    · exact .inr (.inr (.inr (.inl e)))
    · exact .inr (.inr (.inr (.inr (.inl e))))
    · exact .inr (.inr (.inr (.inr (.inr e))))
  have max : g 5 ≤ 24 := by
    obtain ⟨i,_,eq⟩ := mem_image.mp ((usedBins u).orderEmbOfFin_mem size 5)
    have top : (u i).card≤24 := by simpa using card_le_univ (u i)
    exact eq ▸ (inverse top).1
  have first := g.strictMono (by decide : (0:Fin 6)<1)
  have last := g.strictMono (by decide : (4:Fin 6)<5)
  have nz : z 5 ≠ 0 := by unfold z val;split <;> omega
  have one := accepts a (by decide) nz (reach u rfl) (cover u rfl)
  have two := accepts (reverse_panel b) (by decide) nz (reach v same) (cover v same)
  have no := exclude first (g.strictMono (by decide : (1:Fin 6)<2))
    (g.strictMono (by decide : (2:Fin 6)<3)) (g.strictMono (by decide : (3:Fin 6)<4)) last max
  change (!(test panelA (z 0) (z 1) (z 2) (z 3) (z 4) (z 5) &&
    test mirror (z 0) (z 1) (z 2) (z 3) (z 4) (z 5)))=true at no
  simp [one,two] at no

def firstBatch (i : Fin 200) : Word := initial (
  if i.val < 98 then 12 else if i.val < 107 then 11 else if i.val < 119 then 13 else
  if i.val < 126 then 10 else if i.val < 152 then 14 else if i.val < 181 then 8 else 17)

def secondBatch (i : Fin 200) : Word := initial (
  if i.val < 51 then 12 else if i.val < 92 then 11 else if i.val < 102 then 13 else
  if i.val < 106 then 10 else if i.val < 158 then 14 else if i.val < 188 then 8 else 17)

theorem seven_attained :
    Fits panelA firstBatch ∧ Fits panelB (flip secondBatch) ∧
      (univ.image firstBatch ∪ univ.image secondBatch).card=7 := by
  refine ⟨⟨?_,?_,?_,?_⟩,⟨?_,?_,?_,?_⟩,?_⟩ <;> decide +kernel

end GridCheck.Pool
