import Mathlib.Data.Set.Lattice.Indexed
import Mathlib.Data.Set.Lattice.Image

/- Local logic of p. 13. P is an arbitrary family of ground conditions.
   Specify the genericity consequence only for the decision sets in use.
   No quantification over dense sets newly formed in the extension. -/
namespace TowerReview
variable {α β : Type*}

/-- The image of a transitive object's members is the intersection
of its uncollapsed value with the range of the inverse collapse. -/
theorem pointwise_image (R : α → α → Prop) (E : β → β → Prop)
    (σ : α → β) (reflects : ∀ x y, R x y ↔ E (σ x) (σ y)) (m : α) :
    σ '' {x | R x m} = Set.range σ ∩ {z | E z (σ m)} := by
  ext z
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact ⟨⟨x,rfl⟩,(reflects x m).mp hx⟩
  · rintro ⟨⟨x,rfl⟩,e⟩
    exact ⟨x,(reflects x m).mpr e,rfl⟩

theorem proper_image (R : α → α → Prop) (E : β → β → Prop)
    (σ : α → β) (m : α) (z : β) (inside : E z (σ m)) (omitted : z ∉ Set.range σ) :
    σ '' {x | R x m} ≠ {w | E w (σ m)} := by
  intro e
  have h : z ∈ σ '' {x | R x m} := e.symm ▸ (show z ∈ {w | E w (σ m)} from inside)
  obtain ⟨x,_,rfl⟩ := h
  exact omitted ⟨x,rfl⟩

abbrev Poset (α : Type*) := Set (Set α)
abbrev Cut (α : Type*) := Set α → Set α

def EndExt (cut : Cut α) (w y : Set α) : Prop :=
  y ⊆ w ∧ w ∩ cut y = y ∩ cut y

def Compatible (P : Poset α) (cut : Cut α) (x y : Set α) : Prop :=
  ∃ w ∈ P, EndExt cut w x ∧ EndExt cut w y

def Low (cut : Cut α) (S y : Set α) : Prop := y ∩ cut y = S ∩ cut y

/-- The filter axioms and the consequence of meeting the individual
ground dense sets "extend y or be incompatible with y". -/
structure GenericData (P H : Poset α) (cut : Cut α) : Prop where
  sub : H ⊆ P
  directed : ∀ y ∈ H, ∀ z ∈ H, ∃ w ∈ H, EndExt cut w y ∧ EndExt cut w z
  upward : ∀ w ∈ H, ∀ y ∈ P, EndExt cut w y → y ∈ H
  decides : ∀ y ∈ P, ∃ z ∈ H, EndExt cut z y ∨ ¬Compatible P cut z y

variable {P H : Poset α} {cut : Cut α}

theorem member_low (g : GenericData P H cut) {y : Set α} (hy : y ∈ H) :
    Low cut (⋃₀ H) y := by
  ext a
  constructor
  · exact fun h => ⟨Set.mem_sUnion.mpr ⟨y,hy,h.1⟩,h.2⟩
  · rintro ⟨ha,hc⟩
    obtain ⟨z,hz,az⟩ := Set.mem_sUnion.mp ha
    obtain ⟨w,_,wy,wz⟩ := g.directed y hy z hz
    rw [← wy.2]
    exact ⟨wz.1 az,hc⟩

theorem sandwich {w y S : Set α} (a : y ⊆ w) (b : w ⊆ S) (e : Low cut S y) :
    EndExt cut w y := by
  refine ⟨a,Set.Subset.antisymm ?_ ?_⟩
  · intro x hx
    rw [show y ∩ cut y = _ from e]
    exact ⟨b hx.1,hx.2⟩
  · exact fun _ h => ⟨a h.1,h.2⟩

/-- In the application, take the ground Skolem hull of the two ground
conditions. It stays inside the elementary union. -/
def HullInside (P : Poset α) (S : Set α) : Prop :=
  ∀ y ∈ P, y ⊆ S → ∀ z ∈ P, z ⊆ S →
    ∃ w ∈ P, y ⊆ w ∧ z ⊆ w ∧ w ⊆ S

theorem recover (g : GenericData P H cut) (hull : HullInside P (⋃₀ H)) :
    H = {y | y ∈ P ∧ y ⊆ ⋃₀ H ∧ Low cut (⋃₀ H) y} := by
  ext y
  constructor
  · intro hy
    exact ⟨g.sub hy,Set.subset_sUnion_of_mem hy,member_low g hy⟩
  · rintro ⟨yp,ys,ey⟩
    obtain ⟨z,hz,dec⟩ := g.decides y yp
    rcases dec with zy|bad
    · exact g.upward z hz y yp zy
    · have zs := Set.subset_sUnion_of_mem hz
      obtain ⟨w,hw,yw,zw,ws⟩ := hull y yp ys z (g.sub hz) zs
      exact (bad ⟨w,hw,sandwich zw ws (member_low g hz),sandwich yw ws ey⟩).elim

end TowerReview
#print axioms TowerReview.pointwise_image
#print axioms TowerReview.proper_image
#print axioms TowerReview.member_low
#print axioms TowerReview.recover
