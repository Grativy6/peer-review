import SpatialBank
import NoSharedSquare
import NaturalRadius
/-! The vacuum is absent from the center of a three-slice density.
A sparse set can contain an unbounded number of links. -/
open MeasureTheory YM.Wilson.TorusProbe YM.Wilson BothTurns
open scoped InnerProductSpace ComplexOrder
noncomputable section
namespace AllAtOnce
set_option maxHeartbeats 3600000
variable {G W : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
    (π : G →* (W ≃ₗᵢ[ℂ] W)) (hπ : ∀ w, Continuous (fun g => π g w))
    {N : ℕ} [NeZero N] (β : ℝ)
local notation "E" => TorusEdges N
local notation "B" => torusPotential π hπ N β false
local notation "K" => slabKernel π hπ β B

variable (Ω : C(TorusEdges N → G,ℂ)) (r : ℝ)
local notation "Q" => density K Ω r

theorem square_law {D : Set E} (sp : SparseColumns D)
    {e f : E} (le : e ∈ D) (lf : f ∈ D) (ne : e ≠ f)
    (g h : G) (w : trip (E → G)) :
    Q (move (turn e g)*(move (turn f h)*w)) * Q w =
      Q (move (turn e g)*w) * Q (move (turn f h)*w) := by
  have k (y) := slab_cross π hπ β sp le lf ne g h w.1 y
  simp only [density,wing,move,Prod.fst_mul,Prod.snd_mul,one_mul]
  calc
    _ = ((K (turn e g*(turn f h*w.1)) w.2.1).re * (K w.1 w.2.1).re) *
        ((K (turn e g*(turn f h*w.1)) w.2.2).re * (K w.1 w.2.2).re) *
        (((Ω w.2.1).re*(Ω w.2.2).re)^2/r^4) := by ring
    _ = _ := by rw [k,k];ring

theorem two_wings (hb : 0 < β) (hN : 2 ≤ N) (e : E) {g : G}
    (small : Size π g (radius β)) (w : trip (E → G)) :
    Q w ^ 2 ≤ Real.exp 1 ^ 2 * Q (move (turn e g)*w) * Q ((move (turn e g))⁻¹*w) := by
  let b := radius β
  have ok : Allows π (turn e g) (single e b) := by
    intro j
    by_cases eq : j = e
    · subst j; simp only [turn,Function.update_self,single,ite_true]
      exact ⟨(radius_exact hb).1.le,small⟩
    · simp [turn,single,eq,Size]
  have price : β * (BothTurns.energy (single e b)+faces (single e b)/2) ≤ 1 := by
    rw [single_energy,single_faces hN]
    have p : 3*β*b^2 = 1 := (radius_exact hb).2
    linarith only [p]
  have k := curvature π _ hπ hb ok price w.1
  have L := mul_le_mul (k w.2.1) (k w.2.2) (sq_nonneg _) ((sq_nonneg _).trans (k w.2.1))
  have hit := mul_le_mul_of_nonneg_right L
    (sq_nonneg (((Ω w.2.1).re*(Ω w.2.2).re)/r^2))
  simp only [density,wing,move,Prod.fst_mul,Prod.snd_mul,Prod.fst_inv,Prod.snd_inv,inv_one,one_mul]
  apply le_trans _ (hit.trans_eq (by ring))
  exact le_of_eq (by ring)

def Mask {D : Set E} (g : D → G) (φ : D → (E → G) → ℝ) :=
  (∀ e, Continuous (φ e)) ∧ (∀ e x, |φ e x| ≤ 1) ∧
    (∀ e f : D, e ≠ f → ∀ x, φ f (turn e.val (g e)*x) = φ f x)

theorem separate {D : Set E} (sp : SparseColumns D)
    (g : D → G) (φ : D → (E → G) → ℝ) (ok : Mask g φ) :
    Separate (fun e : D => move (turn e.val (g e))) (fun e w => φ e w.1) Q := by
  constructor
  · intro i j ne
    have a : i.val ≠ j.val := fun e => ne (Subtype.ext e)
    simp only [move,Prod.mk_mul_mk,commute a]
  · intro i j ne x
    exact ok.2.2 _ _ ne x.1
  · intro i j ne w
    exact square_law π hπ β Ω r sp i.property j.property
      (fun h => ne (Subtype.ext h)) (g i) (g j) w

#print axioms square_law
#print axioms two_wings
#print axioms separate
end AllAtOnce
