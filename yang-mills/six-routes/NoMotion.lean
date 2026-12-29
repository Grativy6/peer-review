import Obstruction
import CostScale

/-!
A large necessary price limits the motion of the original signal.
Combine the two results without postulating a price, a continuum
field, or a uniform lower bound on the transfer energy.
-/
open Filter
open scoped InnerProductSpace
noncomputable section
namespace SixRoutes
open Refresh
variable {H J K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup J] [InnerProductSpace ℝ J] [CompleteSpace J]
    [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]
    (L : Type*) [NormedAddCommGroup L] [InnerProductSpace ℝ L] [CompleteSpace L]

theorem obstruction {T : H →L[ℂ] H} {v : H} {a β M ε d τ : ℝ}
    (ha : 0 < a) (ht : 0 < τ)
    (paid : Prices T v a β M) (he : 0 < ε) (small : 2*ε < d)
    (enough : a ≤ ε^2*M) (large : factor d τ ε < M)
    (p : PairScale.Probe J K) :
    ¬ Motion L T a β v p d τ := by
  rintro ⟨f,rec,s,u,dist,move⟩
  let w := hot T a v
  obtain ⟨pos,strict,h⟩ := paid.1 ⌈1/a⌉₊
  have late : ‖w‖^2 ≤ (1+ε^2)*ret T a v := by
    have q := enough.trans (mul_le_mul_of_nonneg_left h (sq_nonneg _))
    unfold LateFloor.floorCost at q
    rw [← mul_div_assoc,le_div_iff₀ (sub_pos.mpr strict)] at q
    apply le_of_mul_le_mul_left _ ha
    change a*(‖w‖^2-LateFloor.read T w) ≤ ε^2*(a*LateFloor.read T w) at q
    change a*‖w‖^2 ≤ a*((1+ε^2)*LateFloor.read T w)
    linarith only [q]
  have certified : PairScale.Certified T a β v p (factor d τ ε / (a*β)) :=
    price rec pos ha ht he small late u dist move
  have lower := applies paid certified
  rw [mul_div_cancel₀ _ (mul_pos ha rec.coupling).ne'] at lower
  exact (not_le_of_gt large) lower

theorem limits {d τ : ℝ} (hd : 0 < d) :
    ∀ᶠ n : ℕ in atTop, 1/(n:ℝ) ≤ (d/4)^2 * priceLine n ∧
      factor d τ (d/4) < priceLine n := by
  have m := growth.atTop_mul_const (by positivity : 0 < (d/4)^2)
  filter_upwards [eventually_ge_atTop 1, m.eventually (eventually_ge_atTop 1),
    growth.eventually (eventually_gt_atTop (factor d τ (d/4)))] with n hn high h
  have t := one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 1)
    (show (1:ℝ) ≤ n by exact_mod_cast hn)
  rw [div_one] at t
  exact ⟨t.trans (high.trans_eq (mul_comm _ _)),h⟩

theorem no_motion {d τ : ℝ} (hd : 0 < d) (ht : 0 < τ) :
    ∀ᶠ n : ℕ in atTop, ∀ {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
      (T : V →L[ℂ] V) (v : V) (p : PairScale.Probe J K),
      Prices T v (1/n) ((n:ℝ)^6) (priceLine n) →
      ¬ Motion L T (1/n) ((n:ℝ)^6) v p d τ := by
  filter_upwards [eventually_gt_atTop 0,limits (τ:=τ) hd] with n hn h
  intro V _ _ T v p paid
  exact obstruction L (by positivity) ht paid (by positivity : 0 < d/4)
    (by linarith) h.1 h.2 p

#print axioms obstruction
#print axioms limits
#print axioms no_motion
end SixRoutes

