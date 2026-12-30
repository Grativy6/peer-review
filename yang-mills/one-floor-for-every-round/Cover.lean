import Walk
import Square
open MeasureTheory Filter AllAtOnce YM.Wilson
open scoped Topology
noncomputable section
namespace SiteFloor
set_option maxHeartbeats 1100000
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [ConnectedSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {N : ℕ} [NeZero N]
local notation "E" => TorusEdges N

def Budget (A : Set G) (n : ℕ) :=
  ∀ D : G → ℝ, D 1 = 0 → (∀ x y, D (x*y) ≤ D x + D y) →
    ∀ b : ℝ, 0 ≤ b → (∀ x ∈ A, D x ≤ b) → ∀ x, D x ≤ (n:ℝ)*b

omit [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] in
theorem budget_exists (A : Set G) (h : A ∈ 𝓝 1) : ∃ n : ℕ, 0 < n ∧ Budget A n :=
  word_bound A h

variable (ν : Measure (TorusEdges N → G)) [ν.IsHaarMeasure] [IsProbabilityMeasure ν]
    (F : C(TorusEdges N → G,ℂ))

omit [ConnectedSpace G] in
theorem sum_cover {A : Set G} {n : ℕ} (bn : Budget A n)
    (b : E → ℝ) (hb : ∀ j, 0 ≤ b j) (localBound : ∀ j : E, ∀ g ∈ A, distMove ν F (turn j g)^2 ≤ b j)
    (z : E → G) :
    distMove ν F z ^ 2 ≤ ∑ j, 2 * ((n:ℝ)^2*b j) := by
  have mu (j : E) (g h : G) : turn j (g*h) = turn j g * turn j h := by
    funext k
    by_cases e : k=j <;> simp [turn,e]
  have cu (j : E) : Continuous (turn j : G → E → G) := by
    apply continuous_pi
    intro k
    by_cases e : k=j <;> simp [turn,e,continuous_const,continuous_id']
  have whole (j : E) (g : G) : distMove ν F (turn j g)^2 ≤ (n:ℝ)^2*b j := by
    have h0 : distMove ν F (turn j (1:G)) = 0 := by
      rw [show turn j (1:G) = 1 by funext k; by_cases e : k=j <;> simp [turn,e], dist_one]
    have hs (g h : G) : distMove ν F (turn j (g*h)) ≤
        distMove ν F (turn j g) + distMove ν F (turn j h) := by
      rw [mu]; exact dist_mul _ _ _ _
    have loc (k) (hk : k ∈ A) : distMove ν F (turn j k) ≤ Real.sqrt (b j) :=
      (le_abs_self _).trans (by rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (localBound j k hk))
    have bd := bn _ h0 hs _ (Real.sqrt_nonneg _) loc g
    have t := pow_le_pow_left₀ (show 0 ≤ distMove ν F (turn j g) from Real.sqrt_nonneg _) bd 2
    rwa [mul_pow, Real.sq_sqrt (hb j)] at t
  have ind (s : Finset E) (y : E → G) (hy : ∀ j ∉ s, y j = 1) :
      distMove ν F y ^ 2 ≤ ∑ j ∈ s, 2 * ((n:ℝ)^2*b j) := by
    induction s using Finset.induction_on generalizing y with
    | empty =>
      have eq : y = 1 := funext fun j => hy j (by simp)
      exact (show distMove ν F y ^ 2 ≤ ∑ j ∈ (∅ : Finset E), 2 * ((n:ℝ)^2*b j) by
        rw [eq,dist_one ν F]
        norm_num)
    | @insert j s hj ih =>
      let x := Function.update y j (1:G)
      have sm : ∀ k ∉ s, x k = 1 := by
        intro k h
        by_cases e : k=j
        · simp [x,e]
        · simpa [x,e] using hy k (by simp [h,e])
      have comm (g : G) : x * turn j g = turn j g * x := by
        funext k
        by_cases e : k=j <;> simp [x,turn,e]
      have eq : x * turn j (y j) = y := by
        funext k
        by_cases e : k=j <;> simp [x,turn,e]
      have step := add_link ν F (turn j) (cu j) (mu j) x comm (whole j) (y j)
      rw [eq] at step
      rw [Finset.sum_insert hj,add_comm]
      exact step.trans (add_le_add (ih x sm) le_rfl)
  exact ind Finset.univ z (by simp)

omit [ConnectedSpace G] in
theorem cover {A : Set G} {n : ℕ} (bn : Budget A n)
    {b : ℝ} (hb : 0 ≤ b) (localBound : ∀ j : E, ∀ g ∈ A, distMove ν F (turn j g)^2 ≤ b)
    (z : E → G) :
    distMove ν F z ^ 2 ≤ (Fintype.card E : ℝ) * (2 * ((n:ℝ)^2*b)) := by
  simpa only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] using
    sum_cover ν F bn (fun _ => b) (fun _ => hb) localBound z

#print axioms sum_cover
#print axioms budget_exists
#print axioms cover
end SiteFloor
