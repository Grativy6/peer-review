import Mathlib

/-!
One Carrier, Many Blocks v1.0, §2.2, Proposition 1.
J maps a common coordinate into the next layer. The old state before the
new write is J x. The map J can be an arbitrary bijection of additive spaces.
-/
namespace Review18.Carrier
variable {A B : Type} [AddCommGroup A] [AddCommGroup B]

def pulled (J : A ≃ B) (x : A) (w : B) : A := J.symm (J x + w)
def byWrite (J : A ≃ B) (x : A) (w : B) : A := x + J.symm w
def increment (J : A ≃ B) (x : A) (w : B) : A := pulled J x w - x

theorem exact_repair (J : A ≃ B) (x : A) (w : B) :
    pulled J x w = x + increment J x w := by
  simp [increment]

theorem at_one_step (J : A ≃ B) (x : A) (w : B) :
    pulled J x w = byWrite J x w ↔ J (x + J.symm w) = J x + w := by
  unfold pulled byWrite
  rw [← J.injective.eq_iff]
  simp only [Equiv.apply_symm_apply, eq_comm]

theorem exact_for_all_iff (J : A ≃ B) :
    (∀ x w, pulled J x w = byWrite J x w) ↔ ∀ x y, J (x+y) = J x + J y := by
  constructor
  · intro h x y
    simpa using (at_one_step J x (J y)).mp (h x (J y))
  · intro h x w
    exact (at_one_step J x w).mpr (by rw [h, J.apply_symm_apply])

theorem additive_transports (J : A ≃+ B) (x : A) (w : B) :
    pulled J.toEquiv x w = byWrite J.toEquiv x w :=
  (exact_for_all_iff J.toEquiv).mpr (by intro a b; exact map_add J a b) x w

/-- An invertible, order-preserving piecewise linear transport fixing zero. -/
noncomputable def bent : ℝ ≃ ℝ where
  toFun x := if 0 ≤ x then 2*x else x
  invFun y := if 0 ≤ y then y/2 else y
  left_inv x := by
    dsimp
    split_ifs <;> linarith
  right_inv y := by
    dsimp
    split_ifs <;> linarith

theorem bent_strict : StrictMono bent := by
  intro x y h
  change (if 0 ≤ x then 2*x else x) < (if 0 ≤ y then 2*y else y)
  split_ifs <;> linarith

theorem counterexample :
    bent 0 = 0 ∧ pulled bent 1 (-2) = 0 ∧ byWrite bent 1 (-2) = -1 ∧
    increment bent 1 (-2) = -1 := by
  norm_num [bent, pulled, byWrite, increment]

theorem same_write_different_increment :
    increment bent 1 (-2) ≠ increment bent (-1) (-2) := by
  norm_num [bent, pulled, increment]

theorem affine_zero_control :
    pulled (Equiv.addRight (1 : ℝ)) 3 0 = 3 ∧
    byWrite (Equiv.addRight (1 : ℝ)) 3 0 = 2 := by
  norm_num [pulled, byWrite, Equiv.addRight]

#print axioms exact_repair
#print axioms at_one_step
#print axioms exact_for_all_iff
#print axioms additive_transports
#print axioms bent_strict
#print axioms counterexample
#print axioms same_write_different_increment
#print axioms affine_zero_control
end Review18.Carrier
