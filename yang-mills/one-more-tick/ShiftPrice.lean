import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
The minimal shift for a nonnegative, symmetric finite feature map of the
linear kernel C + s (x·y) on a unit sphere. No affine premise on the map.
Apply to the diagonal of an SU(2) product by repeating one unit quaternion.
-/
noncomputable section
namespace ShiftPrice
open Finset Matrix
variable {I J : Type*} [Fintype I] [Fintype J]
def Fits (f : (I → ℝ) → J → ℝ) (C s : ℝ) : Prop :=
  ∀ x y, x ⬝ᵥ x = 1 → y ⬝ᵥ y = 1 → f x ⬝ᵥ f y = C + s*(x ⬝ᵥ y)

variable [DecidableEq I]
def basis (i : I) : I → ℝ := Pi.single i 1
def mean (f : (I → ℝ) → J → ℝ) (i : I) :=
  (1/2:ℝ) • (f (basis i) + f (-basis i))
def dir (f : (I → ℝ) → J → ℝ) (i : I) :=
  (1/2:ℝ) • (f (basis i) - f (-basis i))
theorem norm_basis (i : I) : basis i ⬝ᵥ basis i = 1 := by simp [basis]
theorem norm_neg (i : I) : (-basis i) ⬝ᵥ (-basis i) = 1 := by
  rw [neg_dotProduct,dotProduct_neg,neg_neg,norm_basis]

variable {f : (I → ℝ) → J → ℝ} {C s : ℝ}
theorem coord_id (h : Fits f C s) (i : I) {x : I → ℝ} (u : x ⬝ᵥ x = 1) :
    mean f i ⬝ᵥ f x = C ∧ dir f i ⬝ᵥ f x = s*x i := by
  unfold mean dir
  simp only [smul_dotProduct, add_dotProduct, sub_dotProduct, smul_eq_mul,
    h _ _ (norm_basis i) u,h _ _ (norm_neg i) u,neg_dotProduct]
  rw [show basis i ⬝ᵥ x = x i by simp [basis]]
  constructor <;> ring

theorem norms (h : Fits f C s) (i : I) :
    mean f i ⬝ᵥ mean f i = C ∧ dir f i ⬝ᵥ dir f i = s := by
  have a := coord_id h i (norm_basis i)
  have b := coord_id h i (norm_neg i)
  constructor
  · conv_lhs => rhs; unfold mean
    rw [dotProduct_smul,dotProduct_add,a.1,b.1,smul_eq_mul]
    ring
  · conv_lhs => rhs; unfold dir
    rw [dotProduct_smul,dotProduct_sub,a.2,b.2,smul_eq_mul]
    simp [basis]
    ring

theorem affine (h : Fits f C s) (i₀ : I) {x : I → ℝ} (u : x ⬝ᵥ x = 1) :
    f x = mean f i₀ + ∑ i, x i • dir f i := by
  let r := f x - (mean f i₀ + ∑ i, x i • dir f i)
  have perp (y : I → ℝ) (hy : y ⬝ᵥ y = 1) : r ⬝ᵥ f y = 0 := by
    unfold r
    rw [sub_dotProduct,add_dotProduct,sum_dotProduct,h _ _ u hy,(coord_id h i₀ hy).1]
    simp_rw [smul_dotProduct,fun i => (coord_id h i hy).2,smul_eq_mul]
    have m : (∑ i, x i * (s*y i)) = s*(x ⬝ᵥ y) := by
      unfold dotProduct
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun _ _ => by ring)
    rw [m];ring
  have self : r ⬝ᵥ r = 0 := by
    conv_lhs => rhs; unfold r
    rw [dotProduct_sub,dotProduct_add,dotProduct_sum,perp _ u]
    have ma : r ⬝ᵥ mean f i₀ = 0 := by
      rw [mean,dotProduct_smul,dotProduct_add,perp _ (norm_basis _),perp _ (norm_neg _)]
      simp
    have mb (i : I) : r ⬝ᵥ dir f i = 0 := by
      rw [dir,dotProduct_smul,dotProduct_sub,perp _ (norm_basis _),perp _ (norm_neg _)]
      simp
    simp [ma,dotProduct_smul,mb]
  exact sub_eq_zero.mp (dotProduct_self_eq_zero.mp self)

omit [DecidableEq I] in
theorem slope_le (b : I → ℝ) (a : ℝ) (ha : 0 ≤ a)
    (h : ∀ x : I → ℝ, x ⬝ᵥ x = 1 → 0 ≤ a + x ⬝ᵥ b) :
    b ⬝ᵥ b ≤ a^2 := by
  have nn : 0 ≤ b ⬝ᵥ b := Finset.sum_nonneg (fun _ _ => mul_self_nonneg _)
  rcases nn.eq_or_lt with eq|pos
  · rw [← eq]; exact sq_nonneg _
  let d := Real.sqrt (b ⬝ᵥ b)
  have dp : 0 < d := Real.sqrt_pos.mpr pos
  have e : d^2 = b ⬝ᵥ b := Real.sq_sqrt nn
  have n : ((-d⁻¹) • b) ⬝ᵥ ((-d⁻¹) • b) = 1 := by
    rw [smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul,← e]
    field_simp
  have k := h _ n
  rw [smul_dotProduct,smul_eq_mul,← e,show -d⁻¹*d^2 = -d by field_simp] at k
  nlinarith

theorem price (h : Fits f C s) (i₀ : I)
    (nn : ∀ x : I → ℝ, x ⬝ᵥ x = 1 → ∀ j, 0 ≤ f x j) :
    (Fintype.card I:ℝ) * s ≤ C := by
  have b (j : J) : (∑ i, dir f i j * dir f i j) ≤ mean f i₀ j * mean f i₀ j := by
    rw [← sq]
    apply slope_le (fun i => dir f i j)
    · simp only [mean,Pi.smul_apply,Pi.add_apply,smul_eq_mul]
      exact mul_nonneg (by norm_num)
        (add_nonneg (nn _ (norm_basis _) j) (nn _ (norm_neg _) j))
    · intro x u
      have t := nn x u j
      rw [affine h i₀ u] at t
      simpa only [Pi.add_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,dotProduct] using t
  have z := Finset.sum_le_sum (s:=Finset.univ) (fun j _ => b j)
  rw [Finset.sum_comm] at z
  change (∑ i, dir f i ⬝ᵥ dir f i) ≤ mean f i₀ ⬝ᵥ mean f i₀ at z
  simpa only [fun i => (norms h i).2,(norms h i₀).1,Finset.sum_const,
    Finset.card_univ,nsmul_eq_mul] using z

theorem quaternion_price (F : (Fin 4 → ℝ) → J → ℝ) (h : Fits F C s)
    (nn : ∀ x : Fin 4 → ℝ, x ⬝ᵥ x = 1 → ∀ j, 0 ≤ F x j) : 4*s ≤ C := by
  simpa using price h 0 nn

#print axioms norm_basis
#print axioms norm_neg
#print axioms quaternion_price
#print axioms coord_id
#print axioms norms
#print axioms affine
#print axioms slope_le
#print axioms price
end ShiftPrice

