import Differences

namespace TowerReview
universe u
open Cardinal
variable {ι α : Type u} [LinearOrder ι]
variable {P H : Poset α} {cut : Cut α}

def Omits (cut : Cut α) (ordinal : ι → α) (D : Set ι) (z : Set α) : Prop :=
  ∃ i ∈ D, ordinal i ∈ cut z ∧ ordinal i ∉ z

/-- Ground argument. The two inputs below stand for regularity plus
unboundedness, and the existence of small high end extensions. -/
theorem dense_omission (ordinal : ι → α) (inj : Function.Injective ordinal) (D : Set ι)
    (room : ∀ y ∈ P, ∃ b, #y < #{i : ι // i ∈ D ∧ i < b})
    (extend : ∀ y ∈ P, ∀ b : ι, ∃ z ∈ P,
      EndExt cut z y ∧ #z ≤ #y ∧ ∀ i < b, ordinal i ∈ cut z)
    (y : Set α) (hy : y ∈ P) :
    ∃ z ∈ P, EndExt cut z y ∧ Omits cut ordinal D z := by
  classical
  obtain ⟨b,many⟩ := room y hy
  obtain ⟨z,hz,extendsY,few,high⟩ := extend y hy b
  refine ⟨z,hz,extendsY,?_⟩
  by_contra all
  have present (i : ι) (hi : i ∈ D ∧ i < b) : ordinal i ∈ z :=
    by_contra fun missing => all ⟨i,hi.1,high _ hi.2,missing⟩
  let lift : {i : ι // i ∈ D ∧ i < b} → ↥z :=
    fun i => ⟨ordinal i.val,present _ i.property⟩
  have injective : Function.Injective lift :=
    fun _ _ eq => Subtype.ext (inj (congrArg Subtype.val eq))
  exact (not_le.mpr many) ((mk_le_of_injective injective).trans few)

omit [LinearOrder ι] in
/-- Extension argument. No cardinal inequalities cross this boundary. -/
theorem frozen_omission (g : GenericData P H cut) (ordinal : ι → α) (D : Set ι)
    (hit : ∃ z ∈ H, Omits cut ordinal D z) :
    ∃ i ∈ D, ordinal i ∉ ⋃₀ H := by
  obtain ⟨z,hz,i,hi,low,out⟩ := hit
  have e := member_low g hz
  refine ⟨i,hi,fun inside => out ?_⟩
  have h : ordinal i ∈ (⋃₀ H) ∩ cut z := ⟨inside,low⟩
  rw [← show z ∩ cut z = _ from e] at h
  exact h.1

/-- The trace class comprises the conditions with the same cutoff and
the same part below it. The arguments P and H here refer to the small poset. -/
def family (P : Poset α) (cut : Cut α) (code : Set ι → α) (y : Set α) : Set (Set ι) :=
  {a | ∃ z ∈ P, cut z = cut y ∧ z ∩ cut z = y ∩ cut y ∧ code a ∈ z}

/-- For any member of the small filter whose family has a missing
first-difference ordinal, low agreement alone admits an outsider. -/
theorem outsider (g : GenericData P H cut) (code : Set ι → α) (ordinal : ι → α)
    (closed : ∀ a b i, code a ∈ ⋃₀ H → code b ∈ ⋃₀ H → First a b i → ordinal i ∈ ⋃₀ H)
    (y : Set α) (hy : y ∈ H)
    (gap : ∃ i ∈ spread (family P cut code y), ordinal i ∉ ⋃₀ H) :
    ∃ z ∈ P, Low cut (⋃₀ H) z ∧ ¬z ⊆ ⋃₀ H ∧ z ∉ H := by
  classical
  obtain ⟨i,⟨a,ha,b,hb,first⟩,out⟩ := gap
  by_contra no
  have present (s : Set ι) (hs : s ∈ family P cut code y) : code s ∈ ⋃₀ H := by
    obtain ⟨z,hz,cc,agree,mem⟩ := hs
    have low : Low cut (⋃₀ H) z := by
      unfold Low
      rw [agree,cc]
      exact member_low g hy
    by_contra bad
    exact no ⟨z,hz,low,fun sub => bad (sub mem),
      fun h => bad (Set.mem_sUnion.mpr ⟨z,h,mem⟩)⟩
  exact out (closed a b i (present _ ha) (present _ hb) first)

/-- Use the large filter only to supply a single permanent omission.
The chosen small condition y and the large filter's meeting of the
appropriate ground dense set remain explicit arguments. -/
theorem two_posets {Big K : Poset α} {bigCut : Cut α}
    (g : GenericData P H cut) (large : GenericData Big K bigCut)
    (inc : ⋃₀ H ⊆ ⋃₀ K) (code : Set ι → α) (ordinal : ι → α)
    (closed : ∀ a b i, code a ∈ ⋃₀ H → code b ∈ ⋃₀ H → First a b i → ordinal i ∈ ⋃₀ H)
    (y : Set α) (hy : y ∈ H)
    (hit : ∃ z ∈ K, Omits bigCut ordinal (spread (family P cut code y)) z) :
    H ≠ {z | z ∈ P ∧ Low cut (⋃₀ H) z} := by
  obtain ⟨i,hi,out⟩ := frozen_omission large _ _ hit
  obtain ⟨z,hz,low,_,no⟩ := outsider g code ordinal closed y hy ⟨i,hi,fun mem => out (inc mem)⟩
  intro eq
  apply no
  exact Set.ext_iff.mp eq z |>.mpr ⟨hz,low⟩

end TowerReview
#print axioms TowerReview.dense_omission
#print axioms TowerReview.frozen_omission
#print axioms TowerReview.outsider
#print axioms TowerReview.two_posets
