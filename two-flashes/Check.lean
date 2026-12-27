import Ledger
import Example

open Filter Topology
open Flashes Flashes.Example
noncomputable section
namespace Flashes.Client

example : (12:ℝ) + 8 = 20 ∧ loss still = 10 ∧ loss kicked = 12 :=
  ⟨by norm_num, losses.1, losses.2.1⟩

example (b : Space) (h : ‖b‖ < 1) (plane : b 1 = 0) :
    read b still = read b kicked ∧ body b still = body b kicked :=
  agree_in_plane b ⟨h,plane⟩

example : read (axis 1) still ≠ read (axis 1) kicked := by
  rw [oblique.1,oblique.2.1]
  norm_num

example (b : Fin 2 → Space) (h : ∀ i, ‖b i‖ < 1) :
    ¬ Identifies (Set.range b) 5 10 :=
  fewer_fail (by decide) b h

example :
    ∃ X : Event Space 5 10, X.m = 1 ∧
      ∀ b ∈ plane, (read b X).1 + (read b X).2 = gamma b * 10 :=
  all_masses _ (by norm_num) (by norm_num)

example (b L : ℝ) :
    (L * Ledger.boost b + L) - L*(Ledger.boost b-1) = 2*L := by ring

example (m m' L : ℝ) (s : Ledger.Episode L)
    (h : Ledger.Calibrated s.b s.K₀ m) (h' : Ledger.Calibrated s.b s.K₁ m')
    (same : s.C₀ = s.C₁) : m - m' = L :=
  Ledger.mass_change s h h' (congrFun same)

/-- If the reference-matching condition is removed, a drift proportional
to gamma-1 can change the inferred coefficient. Algebraic test only. -/
example (L d b : ℝ) :
    (L-d)*(Ledger.boost b - 1) + d*(Ledger.boost b - 1) = L*(Ledger.boost b - 1) := by
  ring

end Flashes.Client
