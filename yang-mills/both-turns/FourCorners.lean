import Opposite
import SlabTotal
import WilsonTorus

open Module YM.Wilson YM.Blocking
open scoped InnerProductSpace
noncomputable section
namespace BothTurns
variable {G V : Type*} [Group G] [NormedAddCommGroup V] [InnerProductSpace ℂ V]
   [FiniteDimensional ℂ V] (π : G →* (V ≃ₗᵢ[ℂ] V))

def tr (x : G) := (character π x).re / (finrank ℂ V : ℝ)
theorem lower_trace {x p m : G} {r : ℝ} (c : Bend π x p m r) :
    tr π p + tr π m - 2*tr π x ≥ -(r^2) := by
  rcases subsingleton_or_nontrivial V with h|h
  · simp [tr,finrank_zero_of_subsingleton]
    positivity
  have hp : 0 < (finrank ℂ V : ℝ) := by exact_mod_cast finrank_pos (R := ℂ) (M := V)
  let b := stdOrthonormalBasis ℂ V
  have aux (i : Fin (finrank ℂ V)) :
      -(r^2) ≤ (inner ℂ (b i) (π p (b i))).re + (inner ℂ (b i) (π m (b i))).re -
        2*(inner ℂ (b i) (π x (b i))).re := by
    let d := (π p (b i)-π x (b i))+(π m (b i)-π x (b i))
    have u := (Complex.abs_re_le_norm (inner ℂ (b i) d)).trans (norm_inner_le_norm _ _)
    rw [b.orthonormal.norm_eq_one,one_mul] at u
    have e := (abs_le.mp (u.trans (c.curve _))).1
    unfold d at e
    simp only [inner_add_right,inner_sub_right,Complex.add_re,Complex.sub_re,
      b.orthonormal.norm_eq_one,mul_one] at e
    linarith only [e]
  have w := Finset.sum_le_sum (s:=Finset.univ) fun i _ => aux i
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
    Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum] at w
  unfold tr
  rw [← add_div,← mul_div_assoc,← sub_div,ge_iff_le,le_div_iff₀ hp]
  simp only [character_sum,Complex.re_sum]
  exact (mul_comm _ _).le.trans w

variable {E : Type*} [Fintype E] {h : E → G} {b : E → ℝ}
def energy (b : E → ℝ) := ∑ e, (b e)^2
def Allows (h : E → G) (b : E → ℝ) := ∀ e, 0 ≤ b e ∧ Size π (h e) (b e)

theorem temporal (small : Allows π h b) (x y : E → G) :
    -energy b ≤ slabScore π (h*x) y + slabScore π (h⁻¹*x) y - 2*slabScore π x y := by
  simp only [energy,slabScore,Finset.mul_sum,← Finset.sum_neg_distrib,
    ← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
  apply Finset.sum_le_sum
  intro e _
  have a := (translated (small e).1 (small e).2 (x e)).join (still π (y e)⁻¹)
  rw [add_zero] at a
  exact lower_trace π a

variable {N : ℕ} [NeZero N]
def sides (b : TorusEdges N → ℝ) (x : Torus3 N) (j l : Fin 3) :=
  b (x,j)+b (torusShift x j,l)+b (torusShift x l,j)+b (x,l)
def faces (b : TorusEdges N → ℝ) :=
  ∑ x, ∑ j, ∑ l with j < l, (sides b x j l)^2

theorem spatial {h : TorusEdges N → G} {b : TorusEdges N → ℝ} (small : Allows π h b)
    {β : ℝ} (hb : 0 < β) (x : TorusEdges N → G) :
    fullSpatial torusShift π β (h*x) + fullSpatial torusShift π β (h⁻¹*x) -
    2*fullSpatial torusShift π β x ≤ β*faces b := by
  simp only [faces,fullSpatial,Finset.mul_sum,← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun l _ => ?_
  have pos (e) := translated (small e).1 (small e).2 (x e)
  have neg (e) := reversed (small e).1 (small e).2 (x e)
  have t := lower_trace π ((((pos (a,j)).join (pos (torusShift a j,l))).join
    (neg (torusShift a l,j))).join (neg (a,l)))
  simp only [wilsonTerm,← div_eq_inv_mul,sliceSquare,Pi.mul_apply,Pi.inv_apply,sides]
  unfold tr at t
  linarith only [mul_le_mul_of_nonneg_left t hb.le]

#print axioms lower_trace
#print axioms temporal
#print axioms spatial
end BothTurns
