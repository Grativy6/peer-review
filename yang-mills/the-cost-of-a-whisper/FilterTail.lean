import WitnessPrice
/-!
A Hilbert space argument for erasing the very high energy tail.
We use no lower bound on positive energies.
-/
open Filter YM.PhysicalTime YM.Wilson YM.Blocking
open scoped Topology InnerProductSpace
noncomputable section
namespace ShortTime
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

def Firm (B : H →L[ℂ] H) : Prop :=
  ∀ x, ‖x - B x‖^2 + ‖B x‖^2 ≤ ‖x‖^2

theorem Firm.complement {B : H →L[ℂ] H} (f : Firm B) : Firm (1-B) := by
  intro x
  simp only [sub_apply,one_apply_eq_self,sub_sub_cancel]
  rw [add_comm]
  exact f x

theorem Firm.con {B : H →L[ℂ] H} (f : Firm B) (x : H) : ‖B x‖ ≤ ‖x‖ := by
  nlinarith only [f x,sq_nonneg ‖x-B x‖,norm_nonneg x]

theorem Firm.power {B : H →L[ℂ] H} (f : Firm B) (n : ℕ) (x : H) :
    ‖(B^n) x‖ ≤ ‖x‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ',mul_apply_eq_comp]
    exact (f.con _).trans ih

theorem Firm.budget {B : H →L[ℂ] H} (f : Firm B) (n : ℕ) (x : H) :
    (n:ℝ) * ‖(B^n) (x-B x)‖^2 + ‖(B^n) x‖^2 ≤ ‖x‖^2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have a := f ((B^n) x)
    rw [show B ((B^n) x) = (B^n) (B x) by
      rw [← mul_apply_eq_comp,← pow_succ',pow_succ,mul_apply_eq_comp],← map_sub] at a
    have c : ‖(B^(n+1)) (x-B x)‖ ≤ ‖(B^n) (x-B x)‖ := by
      rw [pow_succ',mul_apply_eq_comp]
      exact f.con _
    have d := pow_le_pow_left₀ (norm_nonneg _) c 2
    have e : (B^(n+1)) x = (B^n) (B x) := by rw [pow_succ,mul_apply_eq_comp]
    rw [e,Nat.cast_succ]
    linarith only [ih,a,d,mul_le_mul_of_nonneg_left d (Nat.cast_nonneg (α:=ℝ) n)]

theorem dense_approx [CompleteSpace H] (U : H →L[ℂ] H)
    (sym : ∀ x y, inner ℂ (U x) y = inner ℂ x (U y)) (inj : Function.Injective U)
    (v : H) {ε : ℝ} (he : 0 < ε) : ∃ x, ‖v - U x‖ < ε := by
  let R := LinearMap.range U.toLinearMap
  have trivial : Rᗮ = ⊥ := by
    apply (Submodule.eq_bot_iff _).mpr
    intro x hx
    have z := Submodule.inner_right_of_mem_orthogonal
      (show U (U x) ∈ R from ⟨U x,rfl⟩) hx
    rw [sym] at z
    exact inj ((inner_self_eq_zero.mp z).trans (map_zero _).symm)
  have dense : R.topologicalClosure = ⊤ := by
    rw [← R.orthogonal_orthogonal_eq_closure,trivial]
    simp
  have cl : v ∈ closure (R : Set H) := by
    change v ∈ R.topologicalClosure
    rw [dense]
    trivial
  obtain ⟨y,⟨x,rfl⟩,dist⟩ := Metric.mem_closure_iff.mp cl ε he
  rw [dist_eq_norm] at dist
  exact ⟨x,dist⟩

theorem erase [CompleteSpace H] (U : H →L[ℂ] H) (f : Firm U)
    (sym : ∀ x y, inner ℂ (U x) y = inner ℂ x (U y)) (inj : Function.Injective U)
    (v : H) {ε : ℝ} (he : 0 < ε) :
    ∃ n : ℕ, ‖((1-U)^n) v‖ < ε := by
  obtain ⟨x,hx⟩ := dense_approx U sym inj v (half_pos he)
  obtain ⟨n,hn⟩ := exists_nat_gt (‖x‖^2 / (ε/2)^2)
  have p := (div_lt_iff₀ (by positivity : 0 < (ε/2)^2)).mp hn
  have b := f.complement.budget n x
  rw [show x - (1-U) x = U x by simp] at b
  have h : ‖((1-U)^n) (U x)‖ < ε/2 := by
    by_contra! k
    have d := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (half_pos he).le k 2)
      (Nat.cast_nonneg (α:=ℝ) n)
    linarith only [p,b,d,sq_nonneg ‖((1-U)^n) x‖]
  use n
  have c := (norm_add_le (((1-U)^n) (v-U x)) (((1-U)^n) (U x))).trans_lt
    (add_lt_add ((f.complement.power n _).trans_lt hx) h)
  rwa [← map_add,sub_add_cancel,add_halves] at c

structure Law (S : ℝ → H →L[ℂ] H) : Prop where
  flow : IsSemigroup S
  sym : ∀ t, 0 ≤ t → ∀ u v, inner ℂ (S t u) v = inner ℂ u (S t v)
  con : ∀ t, 0 ≤ t → ∀ u, ‖S t u‖ ≤ ‖u‖

variable {S : ℝ → H →L[ℂ] H}

theorem Law.firm (law : Law S) {t : ℝ} (ht : 0 ≤ t) : Firm (S t) := by
  intro x
  have h : 0 ≤ t/2 := by positivity
  have w := law.flow.add_apply _ h _ h x
  rw [add_halves] at w
  have a : (inner ℂ x (S t x)).re = ‖S (t/2) x‖^2 := by
    rw [w,← law.sym _ h,norm_sq_eq_re_inner (𝕜:=ℂ)]
    rfl
  have d := law.con _ h (S (t/2) x)
  rw [← w] at d
  rw [norm_sub_sq (𝕜:=ℂ)]
  change ‖x‖^2 - 2*(inner ℂ x (S t x)).re + ‖S t x‖^2 + ‖S t x‖^2 ≤ ‖x‖^2
  linarith only [a,pow_le_pow_left₀ (norm_nonneg _) d 2]

#print axioms Firm.complement
#print axioms Firm.con
#print axioms Firm.power
#print axioms Firm.budget
#print axioms dense_approx
#print axioms erase
#print axioms Law.firm
end ShortTime

