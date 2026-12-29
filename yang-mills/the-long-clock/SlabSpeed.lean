import BatchGeometry
/-!
The same pair function is evaluated on pairs (0,1), (2,3), ...
A stationary auxiliary flight has a common clock and orthogonal
instantaneous velocities on disjoint pairs. All correlations of the
original signal at the start and finish use its physical clock.
-/
open Filter Set Refresh OneFunction Finset Real
open scoped Topology InnerProductSpace
noncomputable section
namespace LongClock

variable {J K L : Type*} [NormedAddCommGroup J] [InnerProductSpace ℝ J] [CompleteSpace J]
    [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]
    [NormedAddCommGroup L] [InnerProductSpace ℝ L] [CompleteSpace L]
    {N r y β s : ℝ} {p : PairScale.Probe J K} {f : J}

structure Joint (c : ℕ → ℝ) (f : J)
    (P : ℕ → Flight (avg p.observable) (avg p.gradient) L s) (n : ℕ) : Prop where
  before : ∀ j < n, inner ℝ ((P 0).x f) ((P j).x f) = c (2*j)
  after : ∀ j < n, inner ℝ ((P 0).y f) ((P j).y f) = c (2*j)
  disjoint : ∀ t ∈ Ioo (0:ℝ) 1, ∀ i < n, ∀ j < n, i ≠ j →
    inner ℝ ((P i).velocity t) ((P j).velocity t) = 0

omit [CompleteSpace J] [CompleteSpace L] in
theorem compare (x z : J →ₗᵢ[ℝ] L) (f h : J) {n : ℕ} {δ : ℝ}
    (near : ‖f-h‖^2 ≤ δ)
    (corr : ‖f‖^2 - inner ℝ (x f) (z f) ≤ (2*(n:ℝ))*δ) :
    ‖x f-z h‖^2 ≤ (8*(n:ℝ)+2)*δ := by
  have u : ‖x f-z f‖^2 ≤ 4*(n:ℝ)*δ := by
    rw [norm_sub_sq_real,x.norm_map,z.norm_map]
    linarith only [corr]
  have k := twice_cost (x f-z f) (z f-z h)
  rw [sub_add_sub_cancel,← map_sub,z.norm_map] at k
  linarith only [k,u,near]

theorem block {c : ℕ → ℝ} (rec : Record N r y β p f) (hr : 0 < r)
    (law : Returns c) (c0 : c 0=N) (c1 : c 1=r)
    (P : ℕ → Flight (avg p.observable) (avg p.gradient) L s)
    {n : ℕ} (hn : 0 < n) (h : Joint c f P n) :
    ‖(P 0).y f-(P 0).x f‖^2 ≤ (32*(n:ℝ)+2*(β*s^2)/n)*(N-r) := by
  let m := (2*r) • avg p.observable
  let d := fun i => (P i).y m - (P i).x m
  have nn : 0 ≤ N-r := by
    rw [← c0,← c1]
    exact sub_nonneg.mpr (law.mono (by decide : 0 ≤ (1:ℕ)))
  have close : ‖f-m‖^2 ≤ N-r := tracking rec hr
  apply balance _ d hn nn
  · intro j hj
    have corr : ‖f‖^2 - c (2*j) ≤ 2*(j:ℝ)*(N-r) := by
      simpa [rec.mass,loss,c0,c1] using run law 0 (2*j)
    have left := compare (P 0).y (P j).y f m (n:=j) close
      (by rw [h.after j hj]; exact corr)
    have right := compare (P 0).x (P j).x f m (n:=j) close
      (by rw [h.before j hj]; exact corr)
    exact (transfer_error _ _ _ _).trans (by linarith only [left,right])
  · let v := fun i => (P i).velocity
    have b := kinetic v n (‖avg p.gradient‖^2) (fun i _ => (P i).integrable)
      (fun t ht i _ => pow_le_pow_left₀ (norm_nonneg _) ((P i).speed t ht) 2)
      h.disjoint
    have a := derivative rec hr
    have e (i : ℕ) : d i = (2*r*s) • avg (v i) := by
      unfold d m v
      rw [map_smul,map_smul,← smul_sub,(P i).path,smul_smul]
    simp_rw [e]
    rw [← Finset.smul_sum,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,mul_pow]
    have m₁ := mul_le_mul_of_nonneg_left b (mul_nonneg (sq_nonneg (2*r)) (sq_nonneg s))
    have m₂ := mul_le_mul_of_nonneg_left a
      (mul_nonneg (Nat.cast_nonneg (α:=ℝ) n) (sq_nonneg s))
    linarith only [m₁,m₂]

def width (β s : ℝ) := ⌈√β*s/4⌉₊ + 1

theorem optimize (hb : 0 < β) (hs : 0 ≤ s) :
    (32*(width β s:ℝ)+2*(β*s^2)/width β s) ≤ 64+16*√β*s := by
  let b := √β*s
  have q : 0 ≤ b := by unfold b;positivity
  have sub : b/4 ≤ (width β s:ℝ) := by
    unfold width
    rw [Nat.cast_add,Nat.cast_one]
    exact (Nat.le_ceil (b/4)).trans (by linarith)
  have up : (width β s:ℝ) < b/4+2 := by
    unfold width
    rw [Nat.cast_add,Nat.cast_one]
    linarith only [Nat.ceil_lt_add_one (div_nonneg q (by norm_num : (0:ℝ) ≤ 4))]
  have pos : 0 < (width β s:ℝ) := by unfold width;positivity
  have id : β*s^2 = b^2 := by unfold b;rw [mul_pow,sq_sqrt hb.le]
  have a : 2*(β*s^2)/width β s ≤ 8*b := by
    rw [id,div_le_iff₀ pos]
    linarith only [mul_le_mul_of_nonneg_left sub q]
  unfold b at *
  linarith only [a,up]

theorem speed {c : ℕ → ℝ} (rec : Record N r y β p f) (hr : 0 < r)
    (law : Returns c) (c0 : c 0=N) (c1 : c 1=r)
    (P : ℕ → Flight (avg p.observable) (avg p.gradient) L s) (hs : 0 ≤ s)
    (h : Joint c f P (width β s)) :
    ‖(P 0).y f-(P 0).x f‖^2 ≤ (64+16*√β*s)*(N-r) := by
  have nn : 0 ≤ N-r := by
    rw [← c0,← c1]
    exact sub_nonneg.mpr (law.mono (by decide : 0 ≤ (1:ℕ)))
  apply (block rec hr law c0 c1 P (by unfold width;omega) h).trans
  exact mul_le_mul_of_nonneg_right (optimize rec.coupling hs) nn

#print axioms compare
#print axioms block
#print axioms optimize
#print axioms speed
end LongClock

