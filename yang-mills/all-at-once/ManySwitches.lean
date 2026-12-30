import SingleList
/-! Finite product controls. A sum of independent signs saturates the
abstract price with constant density. Parity shows why the masks matter. -/
open scoped Classical
noncomputable section
namespace AllAtOnce.Switches
variable {n : ℕ}
abbrev State (n : ℕ) := Fin n → Bool
def sign (i : Fin n) (x : State n) : ℝ := if x i then 1 else -1
def toggle (i : Fin n) (x : State n) := Function.update x i (!(x i))

theorem reverse (i : Fin n) (x : State n) :
    sign i (toggle i x) = -sign i x := by
  cases a : x i <;> simp [sign,toggle,a]

theorem static {i j : Fin n} (ne : i ≠ j) (x : State n) :
    sign j (toggle i x) = sign j x := by simp [sign,toggle,ne.symm]

theorem involution (i : Fin n) : Function.Involutive (toggle i) := by
  intro x
  funext j
  by_cases e : j=i
  · subst j; simp [toggle]
  simp [toggle,e]

theorem norm (i : Fin n) (x : State n) : sign i x * sign i x = 1 := by
  unfold sign
  split <;> norm_num

def mass (n : ℕ) : ℝ := Fintype.card (State n)
def E (f : State n → ℝ) := (∑ x, f x) / mass n
def R (f φ : State n → ℝ) (i : Fin n) :=
  E (fun x => φ x*(f x - f (toggle i x)))
def linear (a : Fin n → ℝ) (x : State n) := ∑ i, a i*sign i x

theorem constant (t : ℝ) : E (n:=n) (fun _ => t) = t := by
  have p : mass n ≠ 0 := by unfold mass; positivity
  rw [E,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  exact mul_div_cancel_left₀ t p

theorem orth {i j : Fin n} (ne : i ≠ j) :
    ∑ x, sign i x * sign j x = 0 := by
  have h := Equiv.sum_comp ((involution i).toPerm) (fun x => sign i x * sign j x)
  change (∑ x, sign i (toggle i x) * sign j (toggle i x)) = _ at h
  simp_rw [reverse,static ne,neg_mul,Finset.sum_neg_distrib] at h
  linarith only [h]

theorem response (a : Fin n → ℝ) (i : Fin n) :
    R (linear a) (sign i) i = 2*a i := by
  have test (x : State n) : sign i x * (linear a x - linear a (toggle i x)) = 2*a i := by
    rw [linear,linear,← Finset.sum_sub_distrib,Finset.sum_eq_single i,reverse]
    · linarith only [congrArg (fun t : ℝ => a i*t) (norm i x)]
    · intro j _ ne; rw [static ne.symm,sub_self]
    · simp
  rw [R]
  simp_rw [test]
  exact constant _

theorem meanSquare (a : Fin n → ℝ) :
    E (fun x => (linear a x)^2) = ∑ i, (a i)^2 := by
  have one (i : Fin n) : (∑ x, sign i x * linear a x) = a i*mass n := by
    unfold linear
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm,Finset.sum_eq_single i]
    · calc
        _ = ∑ _x : State n, a i := by
          exact Finset.sum_congr rfl fun x _ => by
            rw [mul_left_comm,norm,mul_one]
        _ = _ := by rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mass,mul_comm]
    · intro j _ ne
      simp_rw [mul_left_comm (sign i _) (a j)]
      rw [← Finset.mul_sum,orth ne.symm,mul_zero]
    · simp
  have p : mass n ≠ 0 := by unfold mass; positivity
  rw [E,div_eq_iff p,Finset.sum_mul]
  simp_rw [sq]
  conv_lhs =>
    enter [2,x,1]
    rw [linear]
  simp only [Finset.sum_mul,mul_assoc]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.mul_sum,one]

theorem pooled (a : Fin n → ℝ) :
    (∑ i, (R (linear a) (sign i) i)^2) = 4*E (fun x => (linear a x)^2) := by
  simp_rw [response,meanSquare,mul_pow,Finset.mul_sum]
  norm_num

def parity (x : State n) := ∏ i, sign i x
theorem parity_square (x : State n) : parity x * parity x = 1 := by
  rw [parity,← Finset.prod_mul_distrib]
  simp [norm]

theorem wrong_mask (i : Fin n) : R parity parity i = 2 := by
  have antisym (x : State n) : parity (toggle i x) = -parity x := by
    unfold parity
    have eq : (∏ j ∈ Finset.univ.erase i, sign j (toggle i x)) =
        ∏ j ∈ Finset.univ.erase i, sign j x :=
      Finset.prod_congr rfl fun _ h => static (Finset.mem_erase.mp h).1.symm _
    rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i),
      ← Finset.prod_erase_mul Finset.univ (fun j => sign j x) (Finset.mem_univ i),
      eq,reverse,mul_neg]
  have e (x : State n) : parity x*(parity x-parity (toggle i x)) = 2 := by
    rw [antisym]
    linarith only [parity_square x]
  rw [R]
  simp_rw [e]
  exact constant _

theorem overcount (h : 1 < n) : 4*E (n:=n) (fun x => (parity x)^2) <
    ∑ i : Fin n, (R parity parity i)^2 := by
  have p : (1:ℝ)< n := by exact_mod_cast h
  simp only [sq,parity_square,constant,wrong_mask,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul]
  linarith only [p]

#print axioms reverse
#print axioms static
#print axioms involution
#print axioms norm
#print axioms constant
#print axioms orth
#print axioms response
#print axioms meanSquare
#print axioms pooled
#print axioms parity_square
#print axioms wrong_mask
#print axioms overcount
end AllAtOnce.Switches
