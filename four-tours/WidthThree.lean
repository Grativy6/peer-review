import FourTours
import Mathlib.SetTheory.Cardinal.Finite

/-! The three-row cut description in the review. A missing middle edge
is none. A missing outer edge is some b, where b names the retained
outer edge (true means top). The drawing-to-cut argument is on paper. -/
namespace GridCheck.WidthThree

open Finset

abbrev PathCode := Fin 49 → Option Bool

def Legal (p : PathCode) : Prop :=
  p 0=none ∧ p 48=none ∧ ∀ i : Fin 48, (p i.succ=none ↔ p i.castSucc≠none)

def gap (i : Fin 24) : Fin 49 := ⟨2*i.val+1,by omega⟩

def encode (w : Word) (j : Fin 49) : Option Bool :=
  if h : j.val%2 = 0 then none else
    some (decide ((⟨j.val/2,by omega⟩ : Fin 24) ∈ w))

def decode (p : PathCode) : Word := univ.filter fun i => p (gap i)=some true

theorem middle (w : Word) (j : Fin 49) : encode w j=none ↔ j.val%2=0 := by
  unfold encode;split <;> simp_all

theorem at_gap (w : Word) (i : Fin 24) : encode w (gap i)=some (decide (i ∈ w)) := by
  rw [encode,dif_neg (by unfold gap;dsimp;omega)]
  have eq : (gap i).val/2=i.val := by unfold gap;dsimp;omega
  congr 3
  exact Fin.ext eq

theorem legal (w : Word) : Legal (encode w) := by
  refine ⟨(middle _ _).mpr rfl,(middle _ _).mpr rfl,?_⟩
  intro i
  rw [middle,Ne, middle]
  simp only [Fin.val_succ,Fin.val_castSucc]
  omega

private theorem alternating {p : PathCode} (h : Legal p) (j : Fin 49) :
    p j = none ↔ j.val%2=0 := by
  induction j using Fin.induction with
  | zero => simp [h.1]
  | succ i ih =>
    rw [h.2.2 i,Ne,ih]
    simp only [Fin.val_succ,Fin.val_castSucc]
    omega

theorem roundtrip (w : Word) : decode (encode w)=w := by
  ext i
  simp [decode,at_gap]

theorem complete {p : PathCode} (h : Legal p) : encode (decode p)=p := by
  funext j
  by_cases even : j.val%2=0
  · exact ((middle _ j).mpr even).trans ((alternating h _).mpr even).symm
  let i : Fin 24 := ⟨j.val/2,by omega⟩
  have eq : gap i=j := Fin.ext (by unfold gap i;dsimp;omega)
  have no := mt (alternating h j).mp even
  rw [←eq,at_gap]
  simp only [decode,mem_filter,mem_univ,true_and,eq]
  cases hp : p j with
  | none => exact (no hp).elim
  | some x => cases x <;> decide

theorem size : Nat.card {p : PathCode // Legal p}=N := by
  let e : Word ≃ {p : PathCode // Legal p} :=
    ⟨fun w => ⟨encode w,legal w⟩,fun p => decode p.val,roundtrip,
      fun p => Subtype.ext (complete p.property)⟩
  rw [←Nat.card_congr e,Nat.card_eq_fintype_card,count]

def retained (p : PathCode) (b : Bool) : Finset (Fin 49) :=
  univ.filter fun j => p j ≠ some (!b)

private theorem kept (w : Word) (b : Bool) :
    (retained (encode w) b).card =
      25 + (univ.filter fun i : Fin 24 => decide (i∈w)=b).card := by
  let fixed : Finset (Fin 49) := univ.filter fun i => i.val%2=0
  let active : Finset (Fin 24) := univ.filter fun i => decide (i ∈ w)=b
  have size : fixed.card=25 := by decide +kernel
  have disjoint : Disjoint fixed (active.image gap) := by
    rw [disjoint_left]
    intro j h e
    obtain ⟨i,_,rfl⟩ := mem_image.mp e
    have := (mem_filter.mp h).2
    unfold gap at this;dsimp at this;omega
  have eq : retained (encode w) b = fixed ∪ active.image gap := by
    ext j
    by_cases even : j.val%2=0
    · simp [retained,fixed,even,(middle w j).mpr even]
    let i : Fin 24 := ⟨j.val/2,by omega⟩
    have he : gap i=j := Fin.ext (by unfold gap i;dsimp;omega)
    have member : j∈active.image gap ↔ i∈active := by
      constructor
      · intro h
        obtain ⟨k,hk,e⟩ := mem_image.mp h
        have same : k=i := by
          apply Fin.ext
          have eqv := congrArg Fin.val (e.trans he.symm)
          unfold gap at eqv;dsimp at eqv;omega
        exact same ▸ hk
      · exact fun h => mem_image.mpr ⟨i,h,he⟩
    have atj := at_gap w i
    rw [he] at atj
    simp only [retained,fixed,mem_filter,mem_univ,true_and,even,mem_union,member,active,
      false_or,atj]
    cases b <;> by_cases hv : i∈w <;> simp [hv]
  have inj : Function.Injective gap := by
    intro i j e
    have := congrArg Fin.val e
    apply Fin.ext
    unfold gap at this;dsimp at this;omega
  rw [eq,card_union_of_disjoint disjoint,size,card_image_of_injective _ inj]

theorem observations (w : Word) :
    ((retained (encode w) true).card:ℤ)=37+X w ∧
    ((retained (encode w) false).card:ℤ)=37-X w := by
  have first : (univ.filter fun i : Fin 24 => decide (i∈w)=true) = w := by ext;simp
  have second : (univ.filter fun i : Fin 24 => decide (i∈w)=false) = wᶜ := by ext;simp
  have cap := card_le_univ w
  rw [Fintype.card_fin] at cap
  rw [kept,kept,first,second,card_compl,Fintype.card_fin,X]
  omega

end GridCheck.WidthThree
