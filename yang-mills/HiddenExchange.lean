import FourStates

namespace TwoTimes.Four
noncomputable section

/-- K₂ is K₀ with an extra exchange between states 3 and 4. -/
def K₂ (s : ℝ) (u : V) : V :=
  ⟨(6*u.a + (1+s)*u.c + (1-s)*u.d)/8,
   (6*u.b + (1-s)*u.c + (1+s)*u.d)/8,
   ((1+s)*u.a + (1-s)*u.b + 4*u.c + 2*u.d)/8,
   ((1-s)*u.a + (1+s)*u.b + 2*u.c + 4*u.d)/8⟩

theorem moved (s m x y z : ℝ) :
    K₂ s (vec m x y z) = vec m ((3*x+s*z)/4) (y/2) ((s*x+z)/4) := by
  simp only [K₂,vec]
  congr 1 <;> ring

theorem symmetric₂ (s : ℝ) (u v : V) :
    dot (K₂ s u) v = dot u (K₂ s v) := by
  simp only [dot,K₂]
  ring

def energy₂ (s x y z : ℝ) := visible x y + z^2/4 + 2*loss₀ s x*z

theorem form₂ (s x y z : ℝ) :
    dot (vec 0 x y z) (K₂ s (vec 0 x y z)) / 2 = energy₂ s x y z := by
  rw [moved]
  simp only [dot,vec,energy₂,visible,loss₀]
  ring

theorem pair_data (s x y a b : ℝ) :
    let v := vec 0 x y 0
    let w := vec 0 a b 0
    K₀ s v = K₂ s v ∧
    dot w (K₀ s (K₀ s v)) = dot w (K₂ s (K₂ s v)) := by
  dsimp only
  have eq (l k : ℝ) : K₀ s (vec 0 l k 0) = K₂ s (vec 0 l k 0) := by
    rw [(transfers ..).1, moved]
    simp
  rw [← (symmetric s _ _).1, ← symmetric₂, eq x y, eq a b]
  exact ⟨rfl,rfl⟩

theorem third_reading (s : ℝ) :
    let v := vec 0 1 0 0
    (dot v (K₀ s (K₀ s (K₀ s v))) - dot v (K₂ s (K₂ s (K₂ s v)))) / 2 = s^2/32 := by
  dsimp only
  simp only [dot,K₀,K₂,vec]
  ring

/-- The hidden bound r = 3/4 is deliberately kept unchanged. -/
theorem test₂ (s x y : ℝ) (hs : 0 ≤ s) (ht : s ≤ 1) :
    (15/16-3/4)*(loss₀ s x)^2 + (loss₀ s x)^2/4 ≤
      15/16*(15/16-3/4)*(15/16*N x y 0-visible x y) := by
  have h := mul_nonneg (sub_nonneg.mpr (show s^2 ≤ 1 by nlinarith)) (sq_nonneg x)
  unfold loss₀ N visible
  linarith only [h,sq_nonneg x,sq_nonneg y]

theorem interval₂ (s x y z : ℝ) (hs : 0 ≤ s) (ht : s ≤ 1) :
    N x y z / 8 ≤ energy₂ s x y z ∧ energy₂ s x y z ≤ 15/16 * N x y z := by
  have h := mul_nonneg (sub_nonneg.mpr (show s^2 ≤ 1 by nlinarith)) (sq_nonneg x)
  unfold N energy₂ visible loss₀
  constructor
  · linarith only [h,sq_nonneg (2*s*x+z),sq_nonneg x,sq_nonneg y]
  · linarith only [h,sq_nonneg (3*s*x-4*z),sq_nonneg z,sq_nonneg y]

#print axioms moved
#print axioms symmetric₂
#print axioms form₂
#print axioms pair_data
#print axioms third_reading
#print axioms test₂
#print axioms interval₂
end
end TwoTimes.Four
