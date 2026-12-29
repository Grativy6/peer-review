import Scale

/-!
A computable lower bound on the price in The Other Triangle.
It uses the actual one-step correlation of a heated vector. The
bound exists before one constructs any of the bridge certificates.
-/
open YM.PhysicalTime YM.Wilson YM.Blocking
open scoped InnerProductSpace
noncomputable section
namespace LateFloor
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (T : H →L[ℂ] H) (v : H)

def read : ℝ := (inner ℂ v (T v)).re
def floorCost (a : ℝ) := a * read T v / (‖v‖^2 - read T v)

theorem least {a : ℝ} (ha : 0 < a) (strict : read T v < ‖v‖^2)
    (b : ℝ) (hb : 0 ≤ b) :
    read T v ≤ b/(1+b)*‖v‖^2 ↔ floorCost T v a ≤ a*b := by
  unfold floorCost
  rw [div_le_iff₀ (sub_pos.mpr strict),mul_assoc a b,mul_le_mul_iff_right₀ ha,
    div_mul_eq_mul_div,le_div_iff₀ (by positivity : 0 < 1+b)]
  constructor <;> intro h <;> linarith only [h]

theorem charge {a β K : ℝ} (ha : 0 < a) (k : 0 < K) (strict : read T v < ‖v‖^2)
    (low : β * (‖v‖^2-read T v) ≤ K*‖v‖^2) :
    a*β/K - a ≤ floorCost T v a := by
  unfold floorCost
  rw [le_div_iff₀ (sub_pos.mpr strict),sub_mul,div_mul_eq_mul_div,sub_le_iff_le_add,
      div_le_iff₀ k]
  linarith only [mul_le_mul_of_nonneg_left low ha.le]

theorem paid {a β C : ℝ} (ha : 0 < a)
    {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    {b : PairScale.Probe X Y}
    (strict : let w := (T^⌈1/a⌉₊) v; read T w < ‖w‖^2)
    (cert : PairScale.Certified T a β v b C) :
    floorCost T ((T^⌈1/a⌉₊) v) a ≤ a*β*C := by
  rw [mul_assoc]
  unfold PairScale.Certified at cert
  dsimp only at cert
  exact (least _ _ ha strict _ (mul_nonneg cert.coupling.le cert.static)).mp
    (OneFunction.sharp cert)

variable [CompleteSpace H]
theorem strict {ω : H} {a : ℝ} (ha : 0 < a) (D : H →ₗ.[ℂ] H)
    (phys : VacuumHamiltonian T a ω D)
    (c : inner ℂ ω v = 0) (nz : 0 < ‖v‖^2) :
    0 < read T v ∧ read T v < ‖v‖^2 := by
  obtain ⟨sa,nn,_,_,eq,ker,_⟩ := phys
  obtain ⟨law,gen⟩ := heat_laws D sa nn
  have ne : v ≠ 0 := by intro h; simp [h] at nz
  have p : 0 < (inner ℂ v (T v)).re := by
    rw [← eq]
    exact FirstPositive.heat_pos D sa nn v ne a ha.le
  refine ⟨p,?_⟩
  have con : ‖T v‖ ≤ ‖v‖ := by rw [← eq]; exact (ShortTime.heat_law D sa nn).con _ ha.le _
  by_contra! h
  have zero : v-T v = 0 := by
    apply norm_eq_zero.mp
    apply sq_eq_zero_iff.mp
    apply le_antisymm _ (sq_nonneg _)
    rw [norm_sub_sq (𝕜:=ℂ)]
    change ‖v‖^2 - 2 * read T v + ‖T v‖^2 ≤ 0
    linarith only [h,pow_le_pow_left₀ (norm_nonneg _) con 2]
  have mem := kernel_of_single_step law D sa gen nn ha v
    (by rw [eq]; exact (sub_eq_zero.mp zero).symm)
  rw [ker] at mem
  exact ne (inner_self_eq_zero.mp (Submodule.inner_right_of_mem_orthogonal mem
    (Submodule.mem_orthogonal_singleton_iff_inner_right.mpr c)))

theorem heated {ω : H} {a : ℝ} (ha : 0 < a) (D : H →ₗ.[ℂ] H)
    (phys : VacuumHamiltonian T a ω D)
    (c : inner ℂ ω v = 0) (nz : 0 < ‖v‖^2)
    {β K : ℝ} (hb : 0 < β) (hk : 0 < K)
    (low : β * (‖v‖^2-read T v) ≤ K*‖v‖^2) (k : ℕ) :
    let w := (T^k) v
    0 < read T w ∧ read T w < ‖w‖^2 ∧
    a*β/K - a ≤ floorCost T w a := by
  intro w
  have whole := phys
  obtain ⟨sa,nn,_,_,eq,ker,_⟩ := phys
  obtain ⟨law,gen⟩ := heat_laws D sa nn
  have l := ShortTime.heat_law D sa nn
  have sym : ∀ x y, inner ℂ (T x) y = inner ℂ x (T y) := by
    rw [← eq]; exact l.sym _ ha.le
  have hn : 0 ≤ (k:ℝ)*a := by positivity
  have e : w = heatFlow D sa nn (k*a) v := by
    unfold w
    rw [← eq,semigroup_block_power law ha.le]
  have cm : inner ℂ ω w = 0 := by
    apply Submodule.mem_orthogonal_singleton_iff_inner_right.mp
    rw [← ker,e]
    apply orbit_mem_complement law D sa gen _ _ hn
    rw [ker]; exact Submodule.mem_orthogonal_singleton_iff_inner_right.mpr c
  have ne : v ≠ 0 := by intro h; simp [h] at nz
  have pos (j) : 0 < TurnBack.returnAt T v j := by
    unfold TurnBack.returnAt
    rw [← eq,semigroup_block_power law ha.le]
    exact FirstPositive.heat_pos D sa nn v ne _ (by positivity)
  have p : 0 < ‖w‖^2 := by
    unfold w
    rw [← TurnBack.twice _ _ sym]
    exact pos _
  obtain ⟨live,below⟩ := strict T w ha D whole cm p
  refine ⟨live,below,charge T w ha hk below ?_⟩
  let R := heatFlow D sa nn (a/2)
  have half : 0 ≤ a/2 := by positivity
  have sq : R^2 = T := by
    ext z : 1
    unfold R
    rw [pow_two,mul_apply_eq_comp,← law.add_apply _ half _ half,add_halves,eq]
  have last : TurnBack.returnAt T v (2*k+1) ≤
      (read T w/‖w‖^2)*TurnBack.returnAt T v (2*k) := by
    rw [PairedRate.odd_return T v sym,TurnBack.twice T v sym]
    exact (div_mul_cancel₀ _ p.ne').symm.le
  have back := PairedRate.half_chain _ (fun j => (pos j).le)
    (TurnBack.convex T v R (l.sym _ half) sq) (div_pos live p) last 0 (Nat.zero_le _)
  have rel : read T v ≤ (read T w/‖w‖^2)*‖v‖^2 := by
    simpa [TurnBack.returnAt,read,inner_self_eq_norm_sq_to_K,pow_two] using back
  rw [div_mul_eq_mul_div,le_div_iff₀ p] at rel
  apply le_of_mul_le_mul_right _ nz
  linarith only [mul_le_mul_of_nonneg_right low p.le,mul_le_mul_of_nonneg_left rel hb.le]

#print axioms least
#print axioms charge
#print axioms paid
#print axioms strict
#print axioms heated
end LateFloor

