import Coimage
import Residual
import Deficit
import Panels
import Exceptions
import HalfCut

open CategoryTheory CategoryTheory.Limits Module Erasure

example {C : Type*} [Category C] [Abelian C] {X Y Z : C} (r : X ⟶ Y) (q : X ⟶ Z) :
    Readable r q ↔ kernel.ι r ≫ q = 0 := kernel_test r q

example {C : Type*} [Category C] [Abelian C] {X Y : C} (r : X ⟶ Y) :
    Readable r (𝟙 X) ↔ Mono r := exact_source r

section
variable {K X Y Z : Type*} [Field K] [AddCommGroup X] [Module K X]
  [AddCommGroup Y] [Module K Y] [AddCommGroup Z] [Module K Z]
  [FiniteDimensional K X]

example (r : X →ₗ[K] Y) (t : X →ₗ[K] Z) :
    finrank K (r.prod t).range = finrank K r.range + finrank K (Residual r t) :=
  increment r t

example (r : X →ₗ[K] Y) (t : X →ₗ[K] Z) :
    ∃ side : X →ₗ[K] Residual r t, (r.prod side).ker ≤ t.ker := side_attained r t

example [DecidableEq K] (n : ℕ) (s : Finset K) (g : K → K) :
    min (n+1) s.card ≤ finrank K (Panels.readAll n s g).range + 1 :=
  (Panels.every_subset n s g).2

example [DecidableEq K] (n : ℕ) (s : Finset K) (g : K → K)
    (h : ∀ x ∈ s, g x = 0) (size : n ≤ s.card) :
    finrank K (Panels.readAll n s g).range = n :=
  (Panels.all_blind n s g h).trans (min_eq_left size)
end

open EightEdges
example : keep (hidden 0) = keep (hidden 1) ∧ fourth (hidden 0) ≠ fourth (hidden 1) :=
  ⟨same 0 1,lost⟩

example (x : Source) : readEight (keep x) (fourth x) = eighth x := fourth_repairs x

example : mixed 1 3 first = mixed 1 3 flat ∧ low first 2 ≠ low flat 2 :=
  ⟨first_pair.1,by decide⟩

example (s : Source → Bool) (d : Receipt → Bool → K) :
    ¬ ∀ x, d (keep x) (s x) = fourth x := no_bit s d

example (a b μ x y d : ℝ) (hb : 0 ≤ b)
    (one : |x-μ*min 1 a| ≤ d) (two : |y-μ*min 1 (a+b)| ≤ d)
    (gap : d+d < μ*min (max 0 (1-a)) b) : x < y :=
  separated hb one two gap

example (D M R L P : ℝ) (med : 0 ≤ M-2*L)
    (center : D ≤ 2*(M-2*L)+|M-R|) (pos : 0 ≤ P) (short : R/2-L ≤ P) :
    D ≤ 3*(M-R)+8*P := HalfCut.sharp_scalar med center pos short
