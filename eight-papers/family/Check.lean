import Sampling
import Plateau
import Quintic
import Estimates

/-! Local implications only. None of these examples assumes that an
unproved arithmetic comparison holds in a particular geometric model. -/
open Sampling Plateau Quintic Estimates Finset Filter Topology

example (s : Finset ℕ) (b W : ℕ → ℝ) (lo : ∀ i ∈ s, 0 ≤ b i)
    (hi : ∀ i ∈ s, W i*b i ≤ 2) : ∑ i ∈ s, W i * b i^2 ≤ 2*∑ i ∈ s, b i :=
  linear_cost s b W lo hi

example (w : ℝ) (h : aligns w 1) (k : aligns w 2) : w = 0 :=
  two_ticks (by decide) (by decide) h k

example (i : ℕ) (h : i ≤ 100) : ∃ k : ℤ, 0 ≤ (k:ℝ)-18457556052*tick i ∧
    (k:ℝ)-18457556052*tick i < 1/1000000 := hundred i h

example (N : ℕ) : ¬ ∃ read : (Fin (N+1) → ℕ) → Prop, ∀ r a b,
    (read (fun i => lengthAt r a b i.val) ↔ r=0) := no_prefix_reader N

example (r : ℕ) (a b : List ℕ) : (∃ m, lengthAt r a b (m+1) = lengthAt r a b m) ↔ r=0 :=
  eventually_flat r a b

example (r f g : ℕ → ℝ) (u v c : ℝ) (small : Tendsto r atTop (𝓝[>] 0))
    (hf : Tendsto f atTop (𝓝 u)) (hg : Tendsto g atTop (𝓝 v))
    (id : ∀ n, f n = g n + c * Real.log (r n)) : c = 0 ∧ u = v := no_log small hf hg id

example (t : ℕ → ℝ) (a : ∀ i, 1 < t i) (b : ∀ i, t i ≤ (i:ℝ)+2) :
    (∏ i ∈ range 100, (1-1/t i)) ≤ 1 / 101 := by
  have h := finite_price t a b 100
  norm_num at h ⊢
  exact h

example (η T : ℝ) (a : 0 < η) (b : η < 1) (c : 0 < T) :
    2*T*(η/4)/(1-η/4) < η*T := disk a b c

example (σ ε C : ℝ) (g : ε < σ-1) (p : 0 ≤ C) (a : ℕ → ℝ)
    (h : ∀ n, |a n| ≤ C / ((n:ℝ)+1)*Real.exp (n*(1-σ+ε))) : Summable a :=
  windows g p a h

example (x y : ℤ) (h : 6*x+2*y=0) (k : -2*x+6*y=0) : x=0 ∧ y=0 := valuations x y h k
