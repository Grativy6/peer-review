prelude
import Init.Grind

/-!
  A local algebra check for Mueller I, §3.6 and II, §IV(c).
  The physical inputs (weak-field Hessian, purely electric starting frame,
  action of a Lorentz boost) are derived or stated in the accompanying note.
  This file checks the polynomial consequences. No Mathlib required.
-/

namespace Tidal
open Lean.Grind

structure Spectrum where
  a : Int
  b : Int
  c : Int
deriving DecidableEq

def det (e : Spectrum) := e.a * e.b * e.c

-- r and h denote rho^2 and d^2. Common positive prefactor suppressed.
def tides (r h : Int) : Spectrum := ⟨h - 2*r, r - 2*h, r + h⟩

-- Azimuthal boost with s = sinh(rapidity)^2. Only the real part.
def boost (e : Spectrum) (s : Int) : Spectrum :=
  ⟨(1+s)*e.a - s*e.b, (1+s)*e.b - s*e.a, e.c⟩

def times (n : Int) (e : Spectrum) : Spectrum := ⟨n*e.a, n*e.b, n*e.c⟩

def gauss (k : Spectrum) : Spectrum :=
  ⟨k.a*(k.b+k.c), k.b*(k.a+k.c), k.c*(k.a+k.b)⟩

theorem interior_and_normalization :
    4 < 2*(5 : Int) ∧ (5 : Int) < 2*4 ∧
    tides 5 4 = times 3 ⟨-2,-1,3⟩ := by decide

theorem sign_reversal :
    boost ⟨-2,-1,3⟩ 2 = ⟨-4,1,3⟩ ∧
    det ⟨-2,-1,3⟩ = 6 ∧ det (boost ⟨-2,-1,3⟩ 2) = -12 ∧
    0 < det (tides 5 4) ∧ det (boost (tides 5 4) 2) < 0 := by decide

-- k = (-3,12,4)/sqrt(12). Remove the denominator by homogeneity.
theorem real_strain_numerators :
    gauss ⟨-3,12,4⟩ = times 12 (boost ⟨-2,-1,3⟩ 2) ∧
    (-3 : Int)*12 + (-3)*4 + 12*4 = 0 := by decide

-- Within the annulus take a,b>0 and E=diag(-a,-b,a+b).
-- Multiplying these two diagonal entries by the third gives det E'.
theorem transverse_product {R : Type} [CommRing R] (a b s : R) :
    (-(1+s)*a + s*b) * (-(1+s)*b + s*a) =
      a*b - (a-b)^2*s*(1+s) := by grind

-- det(E+iB) equals det E_initial. The off-diagonal is imaginary.
theorem complex_block {R : Type} [CommRing R] (a b s : R) :
    (-(1+s)*a + s*b) * (-(1+s)*b + s*a) + (a-b)^2*s*(1+s) =
      a*b := by grind

-- On the protected circle the normalized eigenvalues are
-- 2+3q, -1-3q and -1, where q is a squared norm.
theorem protected_product {R : Type} [CommRing R] (q : R) :
    (2+3*q)*(-1-3*q)*(-1) = 2 + 9*q + 9*q^2 := by grind

-- Pointwise reverse direction in Paper II §IV(b). Given x+y+z=0
-- and D^2=-xyz, take k=(-D/x,-D/y,-D/z). The identity below
-- clears the nonzero denominators for the first component. Cycle it.
theorem inverse_component {R : Type} [CommRing R] (x y z D : R)
    (tr : x+y+z = 0) (sq : D^2 = -(x*y*z)) :
    D^2*(y+z) = x*(x*y*z) := by
  have h : y+z = -x := by grind
  rw [h, sq]
  grind

-- A trace-free Gauss spectrum implies det E = -(det K)^2.
theorem gauss_sign {R : Type} [CommRing R] (x y z : R)
    (vac : x*y + x*z + y*z = 0) :
    (x*(y+z)) * (y*(x+z)) * (z*(x+y)) = -(x*y*z)^2 := by
  calc
    _ = (x*y*z)*(x+y+z)*(x*y+x*z+y*z) - (x*y*z)^2 := by grind
    _ = _ := by rw [vac]; grind

#check gauss_sign
#check interior_and_normalization
#check sign_reversal
#check real_strain_numerators
#check transverse_product
#check complex_block
#check protected_product
#check inverse_component
end Tidal

