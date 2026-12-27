import EverySet

/-! What additional evidence restores the ordering?
The second run changes only the multiplier on the same penalty vector. -/
noncomputable section
open Finset Real
namespace Outcome
variable {I : Type} [Fintype I]

theorem factor {e : ℝ} (he : 0 ≤ e) (x : Input I) (i : I) :
    raw e x i = (x.p i * (x.p i+e)) * exp (-x.cost i) := by
  unfold raw loss
  rw [show -(-log (x.p i + e) + x.cost i) = log (x.p i + e) + -x.cost i by ring,
      Real.exp_add, Real.exp_log (add_pos_of_pos_of_nonneg (x.hp i) he),mul_assoc]

def neutral (x : Input I) : Input I :=
  ⟨x.p,fun _ => 0,x.hp,x.total,fun _ => le_rfl⟩

def twice (x : Input I) : Input I :=
  ⟨x.p,fun i => 2*x.cost i,x.hp,x.total,fun i => mul_nonneg (by norm_num) (x.hc i)⟩

/-- If two positive rescalings of p(p+e) agree at all outcomes, the
normalization of p recovers it. This uses no numerical inversion. -/
theorem calibrated {e : ℝ} (he : 0 ≤ e) (x y : Input I) {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b)
    (h : ∀ i, x.p i * (x.p i+e) * a = y.p i * (y.p i+e) * b) :
    x.p = y.p := by
  have aux (u v : Input I) (r s : ℝ) (hr : 0 < r) (hs : s ≤ r)
      (eq : ∀ i, u.p i * (u.p i+e)*r = v.p i * (v.p i+e)*s) : u.p = v.p := by
    have le (i) : u.p i ≤ v.p i := by
      apply le_of_not_gt
      intro bad
      have larger : v.p i * (v.p i + e) < u.p i * (u.p i + e) :=
        by nlinarith [u.hp i, v.hp i]
      have step := mul_lt_mul_of_pos_right larger hr
      have rev := mul_le_mul_of_nonneg_left hs (mul_nonneg (v.hp i).le (add_nonneg (v.hp i).le he))
      linarith [eq i]
    funext i
    by_contra ne
    have strict := sum_lt_sum (s := univ) (fun j _ => le j)
      ⟨i,mem_univ _, lt_of_le_of_ne (le i) ne⟩
    rw [u.total,v.total] at strict
    exact lt_irrefl _ strict
  rcases le_total b a with hba|hab
  · exact aux x y a b ha hba h
  · exact (aux y x b a hb hab fun i => (h i).symm).symm

variable [Nonempty I]
theorem known_prior (x y : Input I) (e b : ℝ) (hb : 0 ≤ b)
    (hp : x.p = y.p) (hr : report e b x = report e b y) :
    best e x = best e y := by
  ext i
  simp only [best, mem_filter, mem_univ, true_and]
  exact forall_congr' fun j => by rw [recover_order _ _ _ hb, recover_order e b y hb,hp,hr]

theorem known_penalties {e b : ℝ} (x y : Input I) (he : 0 ≤ e) (hb : 0 ≤ b)
    (hc : x.cost = y.cost) (hr : report e b x = report e b y) : x.p = y.p := by
  have h1 := add_pos_of_pos_of_nonneg (mass_pos e x) hb
  have h2 := add_pos_of_pos_of_nonneg (mass_pos e y) hb
  refine calibrated he x y h2 h1 ?_
  intro i
  have eq := (div_eq_div_iff h1.ne' h2.ne').mp (congrFun hr i)
  rw [factor he x, factor he y, hc,mul_right_comm _ (exp _) _,mul_right_comm _ (exp _) _] at eq
  exact mul_right_cancel₀ (Real.exp_pos _).ne' eq

theorem neutral_replay {e b : ℝ} (x y : Input I) (he : 0 ≤ e) (hb : 0 ≤ b)
    (h : report e b x = report e b y)
    (control : report e b (neutral x) = report e b (neutral y)) :
    best e x = best e y :=
  known_prior x y e b hb (known_penalties (neutral x) (neutral y) he hb rfl control) h

def ratioScale (e b : ℝ) (x : Input I) :=
  (mass e (twice x)+b) / (mass e x+b)^2

theorem gain_ratio {e b : ℝ} (x : Input I) (he : 0 ≤ e) (hb : 0 ≤ b) (i : I) :
    report e b x i ^ 2 / report e b (twice x) i = x.p i * (x.p i + e) * ratioScale e b x := by
  have hz := add_pos_of_pos_of_nonneg (mass_pos e x) hb
  have ht := add_pos_of_pos_of_nonneg (mass_pos e (twice x)) hb
  have hp := x.hp i
  have hp' := add_pos_of_pos_of_nonneg hp he
  have hxp := Real.exp_pos (-x.cost i)
  have sqexp : exp (-(twice x).cost i) = exp (-x.cost i)^2 := by
    change exp (-(2*x.cost i)) = _
    rw [sq, ← Real.exp_add]
    congr 1; ring
  rw [report, report, factor he, factor he, sqexp, show (twice x).p = x.p from rfl, ratioScale]
  field_simp

theorem two_runs {e b : ℝ} (x y : Input I) (he : 0 ≤ e) (hb : 0 ≤ b)
    (h : report e b x = report e b y)
    (control : report e b (twice x) = report e b (twice y)) :
    x.p = y.p ∧ best e x = best e y := by
  have pos (u : Input I) : 0 < ratioScale e b u :=
    div_pos (add_pos_of_pos_of_nonneg (mass_pos _ _) hb)
      (pow_pos (add_pos_of_pos_of_nonneg (mass_pos _ _) hb) _)
  have same : x.p = y.p := by
    refine calibrated he x y (pos x) (pos y) ?_
    intro i
    rw [← gain_ratio x he hb, ← gain_ratio y he hb,h,control]
  exact ⟨same,known_prior _ _ e b hb same h⟩

/-- With e=0, the doubled report alone orders the original losses. -/
theorem double_order (x : Input I) {b : ℝ} (hb : 0 ≤ b) (i j : I) :
    loss 0 x i ≤ loss 0 x j ↔ report 0 b (twice x) j ≤ report 0 b (twice x) i := by
  have eq (k : I) : raw 0 (twice x) k = exp (-(2*loss 0 x k)) := by
    rw [factor le_rfl]
    change x.p k * (x.p k+0)*exp (-(2*x.cost k)) = _
    rw [loss,add_zero,show -(2*(-log (x.p k)+x.cost k)) =
        (log (x.p k)+log (x.p k)) + -(2*x.cost k) by ring,
        Real.exp_add, Real.exp_add, Real.exp_log (x.hp k)]
  rw [report,report,div_le_div_iff_of_pos_right
      (add_pos_of_pos_of_nonneg (mass_pos _ _) hb),eq,eq,Real.exp_le_exp]
  constructor <;> intro h <;> linarith

#print axioms factor
#print axioms known_prior
#print axioms known_penalties
#print axioms neutral_replay
#print axioms gain_ratio
#print axioms two_runs
#print axioms double_order
end Outcome
