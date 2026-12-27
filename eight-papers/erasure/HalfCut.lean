import Deficit

/-! The scalar part of an adaptive erasure test. Split a source's
outgoing edges by cost per unit weight. The median edge may be split
fractionally in this calculation, never in the actual retained map.
No arithmetic diagram or probability law is assumed. -/
noncomputable section
open Finset
namespace HalfCut
variable {ι : Type*}

/-- Centering at a proposed cost m, rather than the median z, costs
at most one more median deviation and an imbalance of total costs. -/
theorem recenter (s : Finset ι) (f x : ι → ℝ) (m z : ℝ)
    (pos : ∀ i ∈ s, 0 ≤ f i) :
    ∑ i ∈ s, |x i-f i*m| ≤
      2*(∑ i ∈ s, |x i-f i*z|) + |(∑ i ∈ s, x i)-(∑ i ∈ s, f i)*m| := by
  have tri : ∀ i ∈ s, |x i-f i*m| ≤ |x i-f i*z| + f i*|z-m| := by
    intro i hi
    rw [show x i-f i*m = (x i-f i*z)+f i*(z-m) by ring]
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_of_nonneg (pos i hi)]
  have a := sum_le_sum tri
  rw [sum_add_distrib,← sum_mul] at a
  have b := abs_sum_le_sum_abs (fun i => x i - f i*z) s
  rw [sum_sub_distrib,← sum_mul] at b
  have c : (∑ i ∈ s, f i)*|z-m| ≤
      |(∑ i ∈ s,x i) - (∑ i ∈ s,f i)*m| + |(∑ i ∈ s,x i) - (∑ i ∈ s,f i)*z| := by
    conv_lhs => lhs; rw [← abs_of_nonneg (sum_nonneg pos)]
    rw [← abs_mul]
    generalize (∑ i ∈ s, f i) = w
    generalize (∑ i ∈ s, x i) = u
    rw [show w*(z-m) = (u-w*m) - (u-w*z) by ring]
    exact abs_sub _ _
  linarith only [a,b,c]

/-- Split each edge into a lower and upper piece, using proportional
costs for a split edge. Both halves have equal total weight. -/
theorem median (s : Finset ι) (f x l u a b : ι → ℝ) (z : ℝ)
    (weights : ∀ i ∈ s, f i = l i + u i)
    (costs : ∀ i ∈ s, x i = a i + b i)
    (ordered : ∀ i ∈ s, (b i = 0 ∧ u i = 0 ∧ a i ≤ l i*z) ∨
       (a i = 0 ∧ l i = 0 ∧ u i*z ≤ b i) ∨ (a i = l i*z ∧ b i = u i*z))
    (half : ∑ i ∈ s,l i = ∑ i ∈ s,u i) :
    ∑ i ∈ s, |x i-f i*z| = (∑ i ∈ s,x i)-2*(∑ i ∈ s,a i) := by
  have localEq (i) (hi : i ∈ s) :
      |x i-f i*z| = x i-2*a i + (l i-u i)*z := by
    rw [weights i hi,costs i hi]
    rcases ordered i hi with ⟨h,k,t⟩|⟨h,k,t⟩|⟨h,k⟩
    · rw [h,k,abs_of_nonpos (by linarith)];ring
    · rw [h,k,abs_of_nonneg (by linarith)];ring
    · rw [h,k,abs_of_nonneg (by linarith)];ring
  rw [sum_congr rfl localEq,sum_add_distrib,← sum_mul,sum_sub_distrib,
      sum_sub_distrib,← mul_sum,half]
  ring

/-- X is total edge cost minus the proportional prediction.
P bounds the shortfall in the cheaper half. -/
theorem sharp_scalar {D M R L P : ℝ} (med : 0 ≤ M-2*L)
    (centering : D ≤ 2*(M-2*L) + |M-R|) (nonneg : 0 ≤ P)
    (short : R/2-L ≤ P) :
    D ≤ 3*(M-R)+8*P := by
  rcases le_total R M with h|h
  · rw [abs_of_nonneg (by linarith : 0 ≤ M-R)] at centering;linarith
  · rw [abs_of_nonpos (by linarith : M-R ≤ 0)] at centering;linarith

/-- R is the actual total weight times the source marginal m.
The allowance k can be the cut kernel times h/N. -/
theorem local_transfer {D M R L k m : ℝ} (med : 0 ≤ M-2*L)
    (centering : D ≤ 2*(M-2*L) + |M-R|) (nonneg : 0 ≤ k)
    (keep : m ≤ L+k) :
    D ≤ 3*(M-2*m)+8*k+3*|R-2*m| := by
  have h := sharp_scalar med centering (P:=max 0 (R/2-L))
    (le_max_left _ _) (le_max_right _ _)
  rcases le_total 0 (R/2-L) with a|a
  · rw [max_eq_right a] at h;linarith [le_abs_self (R-2*m),abs_nonneg (R-2*m)]
  · rw [max_eq_left a] at h;linarith [neg_le_abs (R-2*m)]

theorem global_transfer (s : Finset ι) (D M R L k m : ι → ℝ)
    (med : ∀ i ∈ s, 0 ≤ M i-2*L i)
    (center : ∀ i ∈ s, D i ≤ 2*(M i-2*L i) + |M i-R i|)
    (pos : ∀ i ∈ s, 0 ≤ k i) (keep : ∀ i ∈ s, m i ≤ L i+k i)
    {U B : ℝ} (whole : (∑ i ∈ s,M i)-2*(∑ i ∈ s,m i) ≤ U)
    (mass : ∑ i ∈ s, |R i-2*m i| ≤ B) :
    ∑ i ∈ s,D i ≤ 3*U+8*(∑ i ∈ s,k i)+3*B := by
  have all := sum_le_sum (s:=s) fun i hi =>
    local_transfer (med i hi) (center i hi) (pos i hi) (keep i hi)
  simp only [sum_add_distrib,← mul_sum,sum_sub_distrib] at all
  linarith

#print axioms recenter
#print axioms median
#print axioms sharp_scalar
#print axioms local_transfer
#print axioms global_transfer
end HalfCut
