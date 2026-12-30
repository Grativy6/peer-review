import Ratios
namespace Guard
noncomputable section

theorem erase_floor (x y : ℕ → ℕ → ℝ) {K H : ℝ} (kp : 0 < K) (hp : 0 < H)
    (links : ∀ n t, x n t ≤ K*y n t ∧ y n t ≤ H*x n t) :
    HasFloor x ↔ HasFloor y :=
  floor_iff _ _ kp hp fun n t =>
    ⟨(div_le_iff₀ kp).mpr ((links n t).1.trans_eq (mul_comm _ _)), (links n t).2⟩

theorem by_erasure (x y z : ℕ → ℕ → ℝ) {K H L R : ℝ}
    (kp : 0 < K) (hp : 0 < H) (lp : 0 < L) (rp : 0 < R)
    (links : ∀ n t, x n t ≤ K*y n t ∧ y n t ≤ H*x n t)
    (prices : ∀ n t, y n t/L ≤ z n t ∧ z n t ≤ R*y n t) :
    HasFloor x ↔ HasFloor z :=
  (erase_floor x y kp hp links).trans (floor_iff y z lp rp prices)

theorem blind_count (m : ℕ) (s : ℕ → ℝ) {D t : ℝ}
    (bounds : ∀ i < m, t^2*s i ≤ D) :
    t^2 * ∑ i ∈ Finset.range m, s i ≤ m*D := by
  rw [Finset.mul_sum]
  exact (Finset.sum_le_sum (s:=Finset.range m) fun i hi =>
    bounds i (Finset.mem_range.mp hi)).trans_eq (by
      rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul])

#print axioms erase_floor
#print axioms by_erasure
#print axioms blind_count
end
end Guard
