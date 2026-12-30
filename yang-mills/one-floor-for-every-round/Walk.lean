import SmallLink

/-! One finite multiplier for every subadditive cost on a compact connected group.
The open cover is built from the neighborhood, without continuity of the costs. -/
open Filter Set
open scoped Topology

namespace SiteFloor

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [ConnectedSpace G]

theorem word_bound (A : Set G) (h : A ∈ 𝓝 1) :
    ∃ n : ℕ, 0 < n ∧ ∀ D : G → ℝ, D 1 = 0 →
      (∀ x y, D (x*y) ≤ D x + D y) →
      ∀ b : ℝ, 0 ≤ b → (∀ x ∈ A, D x ≤ b) → ∀ x, D x ≤ (n : ℝ)*b := by
  let R : ℕ → Set G := fun n => {x | ∀ D : G → ℝ, D 1 = 0 →
    (∀ u v, D (u*v) ≤ D u + D v) →
    ∀ b : ℝ, 0 ≤ b → (∀ u ∈ A, D u ≤ b) → D x ≤ (n : ℝ)*b}
  have mono : Monotone R := by
    intro m n le x hx D zero sub b hb localBound
    exact (hx D zero sub b hb localBound).trans
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr le) hb)
  have step {n : ℕ} {x y : G} (hx : x ∈ R n) (hy : x⁻¹*y ∈ A) : y ∈ R (n+1) := by
    intro D zero sub b hb localBound
    calc
      D y = D (x*(x⁻¹*y)) := by rw [mul_inv_cancel_left]
      _ ≤ D x + D (x⁻¹*y) := sub _ _
      _ ≤ (n : ℝ)*b + b := add_le_add (hx D zero sub b hb localBound) (localBound _ hy)
      _ = _ := by rw [Nat.cast_succ, add_mul, one_mul]
  let U : ℕ → Set G := fun n => interior (R n)
  have thicken {n : ℕ} {x : G} (hx : x ∈ R n) : x ∈ U (n+1) := by
    apply mem_interior_iff_mem_nhds.mpr
    have t : Tendsto (fun y : G => x⁻¹*y) (𝓝 x) (𝓝 1) := by
      simpa only [inv_mul_cancel] using
        (show Continuous (fun y : G => x⁻¹*y) from continuous_const.mul continuous_id).tendsto x
    exact Filter.mem_of_superset (t h) fun _ hy => step hx hy
  have closed : IsClosed (⋃ n, U n) := by
    apply isClosed_iff_frequently.mpr
    intro x hx
    have t : Tendsto (fun y : G => y⁻¹*x) (𝓝 x) (𝓝 1) := by
      simpa only [inv_mul_cancel] using
        (show Continuous (fun y : G => y⁻¹*x) from continuous_id.inv.mul continuous_const).tendsto x
    have near : ∀ᶠ y in 𝓝 x, y⁻¹*x ∈ A := t h
    obtain ⟨y,hy,hit⟩ := (hx.and_eventually near).exists
    obtain ⟨n,hn⟩ := Set.mem_iUnion.mp hy
    exact Set.mem_iUnion.mpr ⟨n+1+1, thicken (step (show y ∈ R n from interior_subset hn) hit)⟩
  have op (n) : IsOpen (U n) := isOpen_interior
  have start : (1 : G) ∈ R 0 := by
    intro D zero _ b _ _
    rw [zero, Nat.cast_zero, zero_mul]
  have cover : (⋃ n, U n) = Set.univ :=
    IsClopen.eq_univ ⟨closed,isOpen_iUnion op⟩
      ⟨1,Set.mem_iUnion.mpr ⟨0+1,thicken start⟩⟩
  have dir : Directed (· ⊆ ·) U :=
    fun m n => ⟨max m n, interior_mono (mono (le_max_left m n)),
      interior_mono (mono (le_max_right m n))⟩
  obtain ⟨n,all⟩ := isCompact_univ.elim_directed_cover U op cover.ge dir
  refine ⟨n+1,Nat.succ_pos n,?_⟩
  intro D zero sub b hb localBound x
  have hx : x ∈ R n := interior_subset (all (Set.mem_univ x))
  have hx' : x ∈ R (n+1) := mono (Nat.le_succ n) hx
  exact hx' D zero sub b hb localBound

#print axioms word_bound
end SiteFloor
