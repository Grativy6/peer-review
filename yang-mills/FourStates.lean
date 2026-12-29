import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
Two reversible four-state transfers. The first two states are observed
separately and the last two are pooled. All coefficients are real.
In K₀ the coupled direction is the slower visible eigenvector.
In K₁ it is tilted partly into the faster one.
-/
namespace TwoTimes.Four
noncomputable section

structure V where
  a : ℝ
  b : ℝ
  c : ℝ
  d : ℝ

def dot (u v : V) : ℝ := u.a*v.a + u.b*v.b + u.c*v.c + u.d*v.d
def vec (m x y z : ℝ) : V := ⟨m+y+x, m+y-x, m-y+z, m-y-z⟩

def K₀ (s : ℝ) (u : V) : V :=
  ⟨(6*u.a + (1+s)*u.c + (1-s)*u.d)/8,
   (6*u.b + (1-s)*u.c + (1+s)*u.d)/8,
   ((1+s)*u.a + (1-s)*u.b + 6*u.c)/8,
   ((1-s)*u.a + (1+s)*u.b + 6*u.d)/8⟩

def K₁ (s : ℝ) (u : V) : V :=
  ⟨(18*u.a + (3+3*s)*u.c + (3-3*s)*u.d)/24,
   (18*u.b + (3+s)*u.c + (3-s)*u.d)/24,
   ((3+3*s)*u.a + (3+s)*u.b + (18-4*s)*u.c)/24,
   ((3-3*s)*u.a + (3-s)*u.b + (18+4*s)*u.d)/24⟩

theorem coords (v : V) :
    ∃ m x y z, v = vec m x y z := by
  refine ⟨(v.a+v.b+v.c+v.d)/4, (v.a-v.b)/2, (v.a+v.b-v.c-v.d)/4,
    (v.c-v.d)/2, ?_⟩
  cases v
  unfold vec
  congr 1 <;> dsimp <;> ring

theorem transfers (s m x y z : ℝ) :
    K₀ s (vec m x y z) = vec m ((3*x+s*z)/4) (y/2) ((s*x+3*z)/4) ∧
    K₁ s (vec m x y z) =
      vec m (3*x/4+s*z/12) (y/2+s*z/6) (3*z/4+s*(x+4*y)/12) := by
  constructor <;> simp only [K₀,K₁,vec] <;> congr 1 <;> ring

theorem symmetric (s : ℝ) (u v : V) :
    dot (K₀ s u) v = dot u (K₀ s v) ∧ dot (K₁ s u) v = dot u (K₁ s v) := by
  constructor <;> simp only [dot,K₀,K₁] <;> ring

theorem probability (s : ℝ) (hs : 0 ≤ s) (ht : s ≤ 1) :
    K₀ s (vec 1 0 0 0) = vec 1 0 0 0 ∧ K₁ s (vec 1 0 0 0) = vec 1 0 0 0 ∧
    0 ≤ 1+s ∧ 0 ≤ 1-s ∧ 0 ≤ 3+3*s ∧ 0 ≤ 3-3*s ∧
    0 ≤ 3+s ∧ 0 ≤ 3-s ∧ 0 ≤ 18-4*s ∧ 0 ≤ 18+4*s := by
  rw [(transfers s 1 0 0 0).1,(transfers s 1 0 0 0).2]
  simp only [mul_zero, add_zero, zero_div, true_and]
  exact ⟨by linarith,by linarith,by linarith,by linarith,
    by linarith,by linarith,by linarith,by linarith⟩

def N (x y z : ℝ) := x^2+2*y^2+z^2
def visible (x y : ℝ) := 3*x^2/4+y^2
def loss₀ (s x : ℝ) := s*x/4
def loss₁ (s x y : ℝ) := s*(x+4*y)/12
def form (x y z b : ℝ) := visible x y + 3*z^2/4 + 2*b*z

theorem forms (s x y z : ℝ) :
    let v := vec 0 x y z
    dot v v / 2 = N x y z ∧
    dot v (K₀ s v) / 2 = form x y z (loss₀ s x) ∧
    dot v (K₁ s v) / 2 = form x y z (loss₁ s x y) := by
  dsimp only
  rw [(transfers s 0 x y z).1, (transfers s 0 x y z).2]
  unfold dot vec N form visible loss₀ loss₁
  constructor
  · dsimp; ring
  constructor <;> dsimp <;> ring

/-- Squared norm bounds for both off-diagonal maps, attained respectively
at (1,0) and (1,2). The visible squared norm is x²+2y². -/
theorem leakage (s x y : ℝ) :
    (loss₀ s x)^2 ≤ s^2/16 * N x y 0 ∧
    (loss₁ s x y)^2 ≤ s^2/16 * N x y 0 ∧
    (loss₀ s 1)^2 = s^2/16 * N 1 0 0 ∧
    (loss₁ s 1 2)^2 = s^2/16 * N 1 2 0 := by
  unfold loss₀ loss₁ N
  refine ⟨?_,?_,?_,?_⟩
  · linarith only [sq_nonneg (s*y)]
  · linarith only [sq_nonneg (s*(2*x-y))]
  · ring
  · ring

theorem positive (s x y z b : ℝ) (hs : 0 ≤ s) (ht : s ≤ 1)
    (hb : b^2 ≤ s^2/16 * N x y 0) : N x y z / 4 ≤ form x y z b := by
  have h := mul_nonneg (sub_nonneg.mpr (show s^2 ≤ 1 by nlinarith))
    (show 0 ≤ N x y 0 by unfold N; nlinarith [sq_nonneg x, sq_nonneg y])
  unfold N at *
  unfold form visible
  linarith only [hb,h,sq_nonneg (4*b+z),sq_nonneg x,sq_nonneg z]

/-- The directional inequality on each retained input, q = 15/16 and r = 3/4. -/
theorem test₁ (s x y : ℝ) (hs : 0 ≤ s) (ht : s ≤ 1) :
    (loss₁ s x y)^2 ≤ (15/16-3/4)*(15/16*N x y 0-visible x y) := by
  have h := mul_nonneg (sub_nonneg.mpr (show s^2 ≤ 1 by nlinarith)) (sq_nonneg (x+4*y))
  unfold loss₁ N visible
  linarith only [h,sq_nonneg (65*x-64*y),sq_nonneg y]

theorem good (s x y z : ℝ) (hs : 0 ≤ s) (ht : s ≤ 1) :
    form x y z (loss₁ s x y) ≤ 15/16 * N x y z := by
  have h := test₁ s x y hs ht
  unfold N at h
  unfold form N
  linarith only [h,sq_nonneg (loss₁ s x y-3/16*z)]

theorem upper₀ (s x y z : ℝ) (hs : 0 ≤ s) :
    form x y z (loss₀ s x) ≤ (3+s)/4 * N x y z := by
  unfold form visible loss₀ N
  linarith only [mul_nonneg hs (sq_nonneg (x-z)), mul_nonneg hs (sq_nonneg y), sq_nonneg y]

theorem scalar_fails (s : ℝ) (hs : 3/4 < s) :
    (15/16-3/4)*(15/16-3/4) < (s/4)^2 := by
  nlinarith

theorem slow (s : ℝ) :
    K₀ s (vec 0 1 0 1) = vec 0 ((3+s)/4) 0 ((3+s)/4) ∧
    form 1 0 1 (loss₀ s 1) = (3+s)/4 * N 1 0 1 := by
  rw [(transfers s 0 1 0 1).1]
  constructor
  · congr 1 <;> ring
  · unfold form visible N loss₀; ring

theorem no_common_q (q : ℝ) (hq : q < 1) :
    ∃ s : ℝ, 0 ≤ s ∧ s < 1 ∧ q * N 1 0 1 < form 1 0 1 (loss₀ s 1) := by
  refine ⟨max 0 q, le_max_left _ _, max_lt (by norm_num) hq, ?_⟩
  rw [(slow _).2]
  unfold N
  linarith only [hq, le_max_right (0:ℝ) q]

theorem second_time (s : ℝ) :
    let u := vec 0 1 0 0
    dot u (K₀ s (K₀ s u)) / 2 = 9/16 + s^2/16 ∧
    dot u (K₁ s (K₁ s u)) / 2 = 9/16 + s^2/144 := by
  dsimp only
  constructor <;> simp only [dot,vec,K₀,K₁] <;> ring

#print axioms coords
#print axioms transfers
#print axioms symmetric
#print axioms probability
#print axioms forms
#print axioms leakage
#print axioms positive
#print axioms test₁
#print axioms good
#print axioms upper₀
#print axioms scalar_fails
#print axioms slow
#print axioms no_common_q
#print axioms second_time
end
end TwoTimes.Four

