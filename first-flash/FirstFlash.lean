import Mathlib

/- Review 16. A synthetic three-tap observation path. The gain equation
   and the response paths are separate claims. No device data are assumed. -/
namespace FirstFlash
noncomputable section

structure Path where
  a : ℝ
  b : ℝ
  c : ℝ

namespace Path

def valid (p : Path) := 0 ≤ p.a ∧ 0 ≤ p.b ∧ 0 ≤ p.c
def dc (p : Path) := p.a + p.b + p.c
def alt (p : Path) := p.a - p.b + p.c
def quad (p : Path) := p.b^2 + (p.a-p.c)^2

/-- Magnitude squared after removing the unit central phase. -/
def power (p : Path) (x : ℝ) :=
  (p.b + (p.a+p.c)*x)^2 + (p.a-p.c)^2*(1-x^2)

/-- Half-DC threshold, inclusive. Unit input lasting one delay interval. -/
def hit (p : Path) := p.dc ≤ 2*p.a ∨ p.dc ≤ 2*p.b ∨ p.dc ≤ 2*p.c

def twice (p : Path) :=
  p.dc ≤ 2*(p.a+p.b) ∨ p.dc ≤ 2*(p.b+p.c)

theorem two_intervals (p : Path) (hp : p.valid) : p.twice := by
  unfold twice dc
  by_cases w : p.c ≤ p.a
  · left; linarith [hp.2.1]
  · right; linarith [hp.2.1]

theorem trig (p : Path) (θ : ℝ) :
    p.power (Real.cos θ) =
    (p.b + (p.a+p.c)*Real.cos θ)^2 + ((p.a-p.c)*Real.sin θ)^2 := by
  unfold power
  rw [← eq_sub_of_add_eq (Real.sin_sq_add_cos_sq θ)]
  ring

/-- A signed reading at half a cycle, and the quarter-cycle power, suffice. -/
theorem rule (p : Path) (hp : p.valid) :
    p.hit ↔ p.alt ≤ 0 ∨ 2*p.b^2 ≤ p.quad := by
  unfold hit dc alt quad
  constructor
  · rintro (ha|hb|hc)
    · right
      have u : p.b ≤ p.a-p.c := by linarith
      nlinarith [hp.2.1]
    · left; linarith
    · right
      have u : p.b ≤ p.c-p.a := by linarith
      nlinarith [hp.2.1]
  · rintro (h|h)
    · right; left; linarith
    · by_cases ha : p.a+p.b+p.c ≤ 2*p.a
      · exact Or.inl ha
      by_cases hc : p.a+p.b+p.c ≤ 2*p.c
      · exact Or.inr (Or.inr hc)
      nlinarith [mul_pos (by linarith : 0 < p.b-p.a+p.c)
        (by linarith : 0 < p.b+p.a-p.c)]

/-- The observations are DC, absolute alternating response and quarter-cycle
    power. L ≤ H is a convention for recovering the unordered pair. -/
structure Fits (p : Path) (L H q : ℝ) : Prop where
  good : p.valid
  total : p.dc = H + L
  half : |p.alt| = H - L
  quarter : p.quad = q

theorem order {p : Path} {L H q : ℝ} (h : p.Fits L H q) :
    (p.b = L ∧ p.a+p.c = H) ∨ (p.b = H ∧ p.a+p.c = L) := by
  have u := h.total
  have v := h.half
  unfold dc at u
  unfold alt at v
  rcases le_total 0 (p.a-p.b+p.c) with hh|hh
  · rw [abs_of_nonneg hh] at v
    left; constructor <;> linarith
  · rw [abs_of_nonpos hh] at v
    right; constructor <;> linarith

/-- Only three magnitude samples are needed to fix the entire sweep. -/
theorem sweep {p : Path} {L H q : ℝ} (h : p.Fits L H q) (x : ℝ) :
    p.power x = q + 2*L*H*x + (L^2+H^2-q)*x^2 := by
  rw [← h.quarter]
  unfold power quad
  rcases order h with k|k <;> rw [k.1, k.2] <;> ring

theorem read_sign {p : Path} {L H q : ℝ} (h : p.Fits L H q) :
    p.hit ↔ p.alt ≤ 0 ∨ 2*L^2 ≤ q := by
  rw [rule p h.good, h.quarter]
  rcases order h with k|k
  · rw [k.1]
  · have m : p.alt ≤ 0 := by
      have l := (abs_nonneg p.alt).trans h.half.le
      unfold alt at *
      linarith
    simp [m]

end Path
end
end FirstFlash
