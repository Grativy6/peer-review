import Mathlib.Tactic.Ring
import Mathlib.Data.List.Nodup

/-! Review 22. Inverting the extra readings at already known, distinct nodes.
Over a commutative ring without zero divisors, including the complex field. -/

namespace Nodes

variable {K : Type*} [CommRing K]

def moment (y : K → K) (m : ℕ) : List K → K
  | [] => 0
  | b :: bs => y b * b ^ m + moment y m bs

/-- Difference adjacent readings to remove a chosen node. -/
theorem shift (bs : List K) (y : K → K) (m : ℕ) (a : K) :
    moment (fun b => y b * (b - a)) m bs = moment y (m+1) bs - a * moment y m bs := by
  induction bs with
  | nil => simp [moment]
  | cons b bs ih => rw [moment, ih, moment, moment, pow_succ]; ring

private theorem sum_zero (bs : List K) (y : K → K) (hz : ∀ b ∈ bs, y b = 0) :
    moment y 0 bs = 0 := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    simp only [List.forall_mem_cons] at hz
    simp [moment, hz.1, ih hz.2]

private theorem subtract (bs : List K) (y z : K → K) (m : ℕ) :
    moment (fun b => y b - z b) m bs = moment y m bs - moment z m bs := by
  induction bs with
  | nil => simp [moment]
  | cons b bs ih => rw [moment, ih, moment, moment]; ring

variable [NoZeroDivisors K]

/-- The first p moments have zero kernel on p distinct nodes. -/
theorem zero_weights (bs : List K) (y : K → K) (distinct : bs.Nodup)
    (read : ∀ m < bs.length, moment y m bs = 0) : ∀ b ∈ bs, y b = 0 := by
  induction bs generalizing y with
  | nil => simp
  | cons a bs ih =>
    obtain ⟨fresh, rest⟩ := List.nodup_cons.mp distinct
    have smaller : ∀ m < bs.length, moment (fun b => y b * (b - a)) m bs = 0 := by
      intro m hm
      have h := shift (a :: bs) y m a
      rw [read _ (Nat.succ_lt_succ hm), read _ (Nat.lt_succ_of_lt hm)] at h
      simpa [moment] using h
    have tail : ∀ b ∈ bs, y b = 0 := by
      intro b hb
      exact (mul_eq_zero.mp (ih _ rest smaller b hb)).resolve_right
        (sub_ne_zero.mpr (fun e => fresh (e ▸ hb)))
    rw [List.forall_mem_cons]
    exact ⟨by simpa [moment, sum_zero bs y tail] using read 0 (Nat.zero_lt_succ _), tail⟩

/-- Equal readings determine equal weights on this support. -/
theorem recover (bs : List K) (y z : K → K) (distinct : bs.Nodup)
    (read : ∀ m < bs.length, moment y m bs = moment z m bs) :
    ∀ b ∈ bs, y b = z b := by
  have hz : ∀ m < bs.length, moment (fun b => y b - z b) m bs = 0 := by
    intro m hm
    rw [subtract, read m hm, sub_self]
  exact fun b hb => sub_eq_zero.mp (zero_weights bs _ distinct hz b hb)

/-- Residual of the next band. Known terms incorporate the high nodes,
weights and the binomial factors. d and e are candidate inverse squared radii. -/
theorem band (bs : List K) (w d e : K → K) (known scale : ℕ → K)
    (distinct : bs.Nodup) (hw : ∀ b ∈ bs, w b ≠ 0)
    (hs : ∀ m < bs.length, scale m ≠ 0)
    (read : ∀ m < bs.length,
      known m - scale m * moment (fun b => w b * d b) m bs =
      known m - scale m * moment (fun b => w b * e b) m bs) :
    ∀ b ∈ bs, d b = e b := by
  have same : ∀ m < bs.length,
      moment (fun b => w b * d b) m bs = moment (fun b => w b * e b) m bs := by
    intro m hm
    apply mul_left_cancel₀ (hs m hm)
    exact sub_left_inj.mp (by simpa only [neg_sub] using congrArg Neg.neg (read m hm))
  intro b hb
  exact mul_left_cancel₀ (hw b hb) (recover bs _ _ distinct same b hb)

#print axioms Nodes.shift
#print axioms Nodes.zero_weights
#print axioms Nodes.recover
#print axioms Nodes.band

end Nodes
