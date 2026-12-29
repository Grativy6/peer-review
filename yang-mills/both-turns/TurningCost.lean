import FourCorners
import TorusGridTest

open Module YM.Wilson YM.Blocking
open scoped InnerProductSpace
noncomputable section
namespace BothTurns
variable {G V : Type*} [Group G] [NormedAddCommGroup V] [InnerProductSpace ℂ V]
   [FiniteDimensional ℂ V] (π : G →* (V ≃ₗᵢ[ℂ] V))

variable {N : ℕ} [NeZero N] (b : TorusEdges N → ℝ)

theorem shifted (i j : Fin 3) :
    (∑ x, (b (torusShift x i,j))^2) = ∑ x, (b (x,j))^2 :=
  Equiv.sum_comp (Equiv.addRight (fun t => if t = i then 1 else 0 : Torus3 N))
    (fun x => (b (x,j))^2)

theorem plane (i j : Fin 3) :
    (∑ x, (sides b x i j)^2) ≤ 8*((∑ x, (b (x,i))^2) + ∑ x, (b (x,j))^2) := by
  have c (a b c d : ℝ) : (a+b+c+d)^2 ≤ 4*(a^2+b^2+c^2+d^2) := by
    linarith only [sq_nonneg (a-b),sq_nonneg (c-d),sq_nonneg (a+b-c-d)]
  apply (Finset.sum_le_sum (s:=Finset.univ) fun x _ =>
    c (b (x,i)) (b (torusShift x i,j)) (b (torusShift x j,i)) (b (x,j))).trans
  rw [← Finset.mul_sum]
  simp only [Finset.sum_add_distrib,shifted]
  exact le_of_eq (by ring)

theorem area : faces b ≤ 16*energy b := by
  have p (x : Torus3 N) :
      (∑ j, ∑ l with j < l, (sides b x j l)^2) =
        (sides b x 0 1)^2 + (sides b x 0 2)^2 + (sides b x 1 2)^2 := by
    simp [Finset.sum_filter,Fin.sum_univ_three]
  unfold faces energy
  rw [Fintype.sum_prod_type]
  simp only [p,Fin.sum_univ_three,Finset.sum_add_distrib]
  linarith only [plane b 0 1,plane b 0 2,plane b 1 2]

open Real (exp exp_add exp_le_exp)
variable [TopologicalSpace G] [IsTopologicalGroup G] (hπ : ∀ v, Continuous (fun g => π g v))
    {β : ℝ} (hb : 0 < β)
local notation "B" => torusPotential π hπ N β false
local notation "K" => slabKernel π hπ β B

include hb in
theorem curvature {h : TorusEdges N → G} (small : Allows π h b)
    {c : ℝ} (room : β * (energy b + faces b/2) ≤ c) (x y : TorusEdges N → G) :
    (K x y).re ^ 2 ≤ exp c * (K (h*x) y).re * (K (h⁻¹*x) y).re := by
  have eq (u : TorusEdges N → G) :
      (K u y).re = exp (-fullSpatial torusShift π β u / 2 + β * slabScore π u y + -B y / 2) := by
    rw [slab_score_eq,← Complex.ofReal_mul,← Complex.ofReal_mul,
      Complex.ofReal_re,exp_add,exp_add,torusPotential,torusPotential_full]
  rw [eq,eq,eq,sq,← exp_add,← exp_add,← exp_add,exp_le_exp]
  linarith only [spatial π small hb x,room,
    mul_le_mul_of_nonneg_left (temporal π small x y) hb.le]

#print axioms shifted
#print axioms plane
#print axioms area
#print axioms curvature
end BothTurns
