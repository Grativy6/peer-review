import FirstPositive
import BandReader
/-!
The release's actual gridPair at integer times zero and one. The norm
of the recorded polynomial before taking an OS quotient does not enter
the argument until the explicitly named estimate on the first step.
-/
open Filter Set Real YM.Wilson YM.Mosco
open scoped Topology InnerProductSpace
noncomputable section
namespace WitnessPrice
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

theorem after_two (T : H →L[ℂ] H)
    (sym : ∀ u v, inner ℂ (T u) v = inner ℂ u (T v))
    (con : ∀ v, ‖T v‖ ≤ ‖v‖) (v : H) (n : ℕ) (enough : 2 ≤ n) :
    (inner ℂ v ((T^n) v)).re ≤ ‖T v‖^2 := by
  have power (k : ℕ) (x : H) : ‖(T^k) x‖ ≤ ‖x‖ := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ',mul_apply_eq_comp]
      exact (con _).trans ih
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le enough
  rw [hk, show 2+k=k+1+1 by omega,pow_succ' T (k+1),mul_apply_eq_comp,
    ← sym,pow_succ T k,mul_apply_eq_comp,sq]
  exact (Complex.re_le_norm _).trans ((norm_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_left (power k (T v)) (norm_nonneg _)))

variable {V : ℕ → Type*} [∀ i, NormedAddCommGroup (V i)]
    [∀ i, InnerProductSpace ℂ (V i)]
    (T : ∀ i, V i →L[ℂ] V i) (v : ∀ i, V i) (a : ℕ → ℝ)

theorem zero_signal {x r : ℝ} (hr : 0 < r)
    (live : ∀ᶠ i in atTop, r ≤ ‖v i‖^2)
    (match0 : Tendsto (gridPair T a v 0) atTop (𝓝 x)) : 0 < x := by
  apply hr.trans_le
  apply ge_of_tendsto match0
  filter_upwards [live] with i h
  simp only [gridPair,gridIndex,Nat.cast_zero,zero_div,Nat.floor_zero,pow_zero,one_apply_eq_self]
  rwa [show (inner ℂ (v i) (v i)).re = ‖v i‖^2 from
    (norm_sq_eq_re_inner (𝕜:=ℂ) _).symm]

theorem price (ha : ∀ i, 0 < a i) (az : Tendsto a atTop (𝓝 0))
    (sym : ∀ i u w, inner ℂ (T i u) w = inner ℂ u (T i w))
    (con : ∀ i w, ‖T i w‖ ≤ ‖w‖) {s : ℝ} (hs : 0 < s)
    (match1 : Tendsto (gridPair T a v 1) atTop (𝓝 s))
    (B : ℕ → ℝ) (one : ∀ᶠ i in atTop, ‖T i (v i)‖ ≤ B i) :
    ∀ᶠ i in atTop, √(s/2) ≤ B i := by
  have small : ∀ᶠ i in atTop, a i < 1/2 :=
    az.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2))
  filter_upwards [one,small,match1.eventually (lt_mem_nhds (show s/2 < s by linarith))]
    with i bound m high
  have n : 2 ≤ gridIndex (a i) 1 := by
    apply Nat.le_floor
    apply (le_div_iff₀ (ha i)).mpr
    norm_num
    linarith
  apply le_trans _ bound
  apply Real.sqrt_le_iff.mpr
  exact ⟨norm_nonneg _,(le_of_lt high).trans (after_two (T i) (sym i) (con i) (v i) _ n)⟩

theorem no_vanishing {s : ℝ} (hs : 0 < s) (B : ℕ → ℝ)
    (lower : ∀ᶠ i in atTop, √(s/2) ≤ B i) :
    ¬ Tendsto B atTop (𝓝 0) := by
  intro h
  have t := ge_of_tendsto h lower
  exact (not_le_of_gt (sqrt_pos.mpr (by positivity : 0 < s/2))) t

#print axioms after_two
#print axioms zero_signal
#print axioms price
#print axioms no_vanishing
end WitnessPrice

