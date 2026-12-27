import Mathlib.CategoryTheory.Abelian.Basic

/-! A categorical analogue of APCI for the retained map R and
the question T. Use arbitrary probes, not points of a chosen concrete
realization. The decoder need only act on the coimage of R. -/
open CategoryTheory CategoryTheory.Limits
namespace Erasure

universe u v
variable {C : Type u} [Category.{v} C] [Abelian C] {X Y Z : C}

def Readable (R : X ⟶ Y) (T : X ⟶ Z) : Prop :=
  ∃ d : Abelian.coimage R ⟶ Z, Abelian.coimage.π R ≫ d = T

def Agrees (R : X ⟶ Y) (T : X ⟶ Z) : Prop :=
  ∀ {P : C} (x y : P ⟶ X), x ≫ R = y ≫ R → x ≫ T = y ≫ T

theorem factors_agree {R : X ⟶ Y} {T : X ⟶ Z} (h : Readable R T) :
    Agrees R T := by
  obtain ⟨d,rfl⟩ := h
  intro P x y e
  have eq : x ≫ Abelian.coimage.π R = y ≫ Abelian.coimage.π R := by
    apply (cancel_mono (Abelian.factorThruCoimage R)).mp
    simp only [Category.assoc,Abelian.coimage.fac,e]
  rw [← Category.assoc,eq,Category.assoc]

theorem agrees_kills {R : X ⟶ Y} {T : X ⟶ Z} (h : Agrees R T) :
    kernel.ι R ≫ T = 0 := by
  simpa using h (kernel.ι R) 0 (by simp)

theorem kills_factors {R : X ⟶ Y} {T : X ⟶ Z} (h : kernel.ι R ≫ T = 0) :
    Readable R T :=
  ⟨cokernel.desc (kernel.ι R) T h,cokernel.π_desc _ _ _⟩

theorem reachable_iff (R : X ⟶ Y) (T : X ⟶ Z) : Readable R T ↔ Agrees R T :=
  ⟨factors_agree,fun h => kills_factors (agrees_kills h)⟩

theorem kernel_test (R : X ⟶ Y) (T : X ⟶ Z) :
    Readable R T ↔ kernel.ι R ≫ T = 0 :=
  ⟨fun h => agrees_kills (factors_agree h), kills_factors⟩

theorem exact_source (R : X ⟶ Y) : Readable R (𝟙 X) ↔ Mono R := by
  rw [reachable_iff]
  constructor
  · intro h
    exact ⟨fun x y he => by simpa using h x y he⟩
  · intro h P x y he
    rw [(cancel_mono R).mp he]

theorem lost_forever {R : X ⟶ Y} {T : X ⟶ Z} (h : ¬ Readable R T)
    {U : C} (post : Y ⟶ U) : ¬ Readable (R ≫ post) T := by
  intro r
  apply h
  apply (reachable_iff _ _).mpr
  intro P x y he
  exact factors_agree r x y (by rw [← Category.assoc,he,Category.assoc])

#print axioms reachable_iff
#print axioms kernel_test
#print axioms exact_source
#print axioms lost_forever
end Erasure
