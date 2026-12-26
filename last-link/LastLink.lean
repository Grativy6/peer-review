import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Data.Real.Pointwise

/-!
A five-dimensional test for the remark following (14.1) of
T. Tao, arXiv:2612.21477v2. Both objective sets use the operator norm
on a complex inner product space. The bound is over ALL polynomials.
-/
noncomputable section
namespace LastLink

open Polynomial
open scoped InnerProductSpace Pointwise

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

abbrev H := EuclideanSpace ℂ (Fin 5)
abbrev Op := H →L[ℂ] H

def e (i : Fin 5) : H := EuclideanSpace.single i 1

def values (T : E →L[ℂ] E) (v w : E) (m : ℕ) : Set ℝ :=
  {x | ∃ p : ℂ[X], X^m ∣ p ∧ ‖aeval T p‖ ≤ 1 ∧ x = ‖⟪aeval T p v, w⟫_ℂ‖}

def reach (T : E →L[ℂ] E) (v w : E) (m : ℕ) := sSup (values T v w m)

def shift (a t : ℝ) : Op :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x : H => WithLp.toLp 2 ![0, (a:ℂ)*x 0, x 1, x 2, (t:ℂ)*x 3]
      map_add' := by
        intro x y
        ext i
        fin_cases i <;> simp [mul_add]
      map_smul' := by
        intro c x
        ext i
        fin_cases i <;> simp [mul_left_comm] }

variable {a t : ℝ}

theorem act (x : H) :
    shift a t x = WithLp.toLp 2 ![0, (a:ℂ)*x 0, x 1, x 2, (t:ℂ)*x 3] := rfl

@[simp] theorem basis_norm (i : Fin 5) : ‖e i‖ = 1 := by simp [e]

theorem measure (x : H) (i : Fin 5) : ‖⟪x, e i⟫_ℂ‖ = ‖x i‖ := by
  simp [e, EuclideanSpace.inner_single_right]

theorem first : shift a t (e 0) = (a:ℂ) • e 1 := by
  ext i
  fin_cases i <;> simp [act, e]

theorem second : shift a t (e 1) = e 2 := by
  ext i
  fin_cases i <;> simp [act, e]

theorem third : shift a t (e 2) = e 3 := by
  ext i
  fin_cases i <;> simp [act, e]

theorem fourth : shift a t (e 3) = (t:ℂ) • e 4 := by
  ext i
  fin_cases i <;> simp [act, e]

theorem norm_sq (x : H) :
    ‖x‖^2 = ‖x 0‖^2+‖x 1‖^2+‖x 2‖^2+‖x 3‖^2+‖x 4‖^2 := by
  simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ, add_assoc]

theorem norm_shift (ha : 0<a) (at' : a≤t) (ht : t≤1) : ‖shift a t‖ = 1 := by
  have pos := ha.trans_le at'
  apply le_antisymm
  · apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
    intro x
    rw [one_mul, ←sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sq, norm_sq]
    have small (r : ℝ) (hr : 0<r) (le : r≤1) (v : ℂ) :
        ‖(r:ℂ)*v‖^2 ≤ ‖v‖^2 := by
      rw [sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)]
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr]
      exact mul_le_of_le_one_left (norm_nonneg _) le
    change ‖(0:ℂ)‖^2 + ‖(a:ℂ)*x 0‖^2 + ‖x 1‖^2 + ‖x 2‖^2 + ‖(t:ℂ)*x 3‖^2 ≤ _
    rw [norm_zero]
    linarith only [small a ha (at'.trans ht) (x 0), small t pos ht (x 3), sq_nonneg ‖x 4‖]
  · have h := (shift a t).le_opNorm (e 1)
    simpa [second] using h

theorem square_unit : ((shift a t)^2 : Op) (e 1) = e 3 := by
  simp [pow_two, second, third]

theorem cube_form (x : H) :
    ((shift a t)^3 : Op) x = WithLp.toLp 2 ![0, 0, 0, (a:ℂ)*x 0, (t:ℂ)*x 1] := by
  rw [pow_succ,pow_two,mul_apply_eq_comp,mul_apply_eq_comp]
  simp [act]

theorem norm_square (ha : 0<a) (at' : a≤t) (ht : t≤1) : ‖shift a t ^ 2‖ = 1 := by
  apply le_antisymm
  · simpa only [norm_shift ha at' ht, one_pow] using norm_pow_le (shift a t) 2
  · have h := (shift a t ^ 2 : Op).le_opNorm (e 1)
    simpa only [square_unit, basis_norm, mul_one] using h

theorem norm_cube (ha : 0<a) (at' : a≤t) : ‖shift a t ^ 3‖ = t := by
  have pos := ha.trans_le at'
  apply le_antisymm
  · apply ContinuousLinearMap.opNorm_le_bound _ pos.le
    intro x
    rw [←sq_le_sq₀ (norm_nonneg _) (mul_nonneg pos.le (norm_nonneg _)), mul_pow,
      norm_sq, norm_sq, cube_form]
    change ‖(0:ℂ)‖^2 + ‖(0:ℂ)‖^2 + ‖(0:ℂ)‖^2 + ‖(a:ℂ)*x 0‖^2 + ‖(t:ℂ)*x 1‖^2 ≤ _
    simp only [norm_zero, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos pos, abs_of_pos ha, mul_pow]
    have le := mul_le_mul_of_nonneg_right
      ((sq_le_sq₀ ha.le pos.le).mpr at') (sq_nonneg ‖x 0‖)
    linarith only [le, sq_nonneg (t*‖x 2‖), sq_nonneg (t*‖x 3‖), sq_nonneg (t*‖x 4‖)]
  · have h := (shift a t ^ 3 : Op).le_opNorm (e 1)
    rw [pow_succ',mul_apply_eq_comp,square_unit,fourth,norm_smul,Complex.norm_real,
      Real.norm_eq_abs,abs_of_pos pos,basis_norm,basis_norm,mul_one,mul_one] at h
    exact h

theorem square_source : ((shift a t)^2 : Op) (e 0) = (a:ℂ) • e 2 := by
  simp [pow_two, first, second]

theorem cube_source : ((shift a t)^3 : Op) (e 0) = (a:ℂ) • e 3 := by
  rw [pow_succ',mul_apply_eq_comp,square_source,map_smul,third]

theorem commute_eval (T : Op) (p : ℂ[X]) : T * aeval T p = aeval T p * T := by
  have h := congrArg (aeval T) (mul_comm (X : ℂ[X]) p)
  simpa only [map_mul,aeval_X] using h

theorem pair_bound (S : Op) (le : ‖S‖ ≤ 1) (x : H) (i : Fin 5) :
    ‖⟪S x, e i⟫_ℂ‖ ≤ ‖x‖ := by
  rw [measure]
  exact (PiLp.norm_apply_le (S x) i).trans ((S.le_opNorm x).trans
    (mul_le_of_le_one_left (norm_nonneg _) le))

theorem ordinary (ha : 0<a) (at' : a≤t) (ht : t≤1) :
    reach (shift a t) (((shift a t)^2 : Op) (e 0)) (e 3) 0 = a := by
  rw [square_source]
  apply IsGreatest.csSup_eq
  constructor
  · refine ⟨X,by rw [pow_zero];exact one_dvd _,?_,?_⟩
    · rw [aeval_X,norm_shift ha at' ht]
    · rw [aeval_X,map_smul,third,measure]
      simp [e,Complex.norm_real,abs_of_pos ha]
  · rintro x ⟨p,_,h,rfl⟩
    have low := pair_bound _ h ((a:ℂ) • e 2) 3
    rwa [norm_smul,basis_norm,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ha] at low

theorem modified (ha : 0<a) (at' : a≤t) :
    reach (shift a t) (e 0) (e 3) 2 = a / t := by
  have pos := ha.trans_le at'
  let T := shift a t
  apply IsGreatest.csSup_eq
  constructor
  · refine ⟨X^3 * C (t:ℂ)⁻¹,
      dvd_mul_of_dvd_left (pow_dvd_pow _ (by decide : 2≤3)) _,?_,?_⟩
    · rw [mul_comm, map_mul, aeval_C, map_pow, aeval_X, ←Algebra.smul_def,
        norm_smul,norm_cube ha at',norm_inv,Complex.norm_real,Real.norm_eq_abs,
        abs_of_pos pos,inv_mul_cancel₀ pos.ne']
    · rw [mul_comm, map_mul, aeval_C, map_pow, aeval_X, ←Algebra.smul_def,
        smul_apply,cube_source,measure]
      simp [e,Complex.norm_real,abs_of_pos ha,abs_of_pos pos,div_eq_mul_inv,mul_comm]
  · rintro x ⟨p,_,h,rfl⟩
    let S := aeval T p
    have h1 : ‖(S (e 1)) 4‖ ≤ 1 := by
      have low := pair_bound S h (e 1) 4
      rwa [measure,basis_norm] at low
    have comm : T (S (e 0)) = S (T (e 0)) := by
      rw [←mul_apply_eq_comp,←mul_apply_eq_comp,commute_eval]
    have eq := congrArg (fun x : H => x 4) comm
    change (t:ℂ)*(S (e 0)) 3 = (S (shift a t (e 0))) 4 at eq
    rw [first,map_smul,PiLp.smul_apply,smul_eq_mul] at eq
    have same := congrArg norm eq
    simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos pos,abs_of_pos ha] at same
    rw [measure,le_div_iff₀ pos,mul_comm]
    exact same.trans_le (mul_le_of_le_one_right ha.le h1)

/-- The entire sequence of pairings is independent of the last weight. -/
theorem moment (a t : ℝ) (p : ℂ[X]) :
    (aeval (shift a t) p (e 0)) 3 = p.coeff 3 * a := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [map_add, add_apply, PiLp.add_apply, hp, hq,
      coeff_add, add_mul]
  | monomial n c =>
    rw [←C_mul_X_pow_eq_monomial, map_mul, map_pow, aeval_X, aeval_C, ←Algebra.smul_def,
      smul_apply, PiLp.smul_apply, smul_eq_mul, C_mul_X_pow_eq_monomial, coeff_monomial]
    match n with
    | 0 => simp [e]
    | 1 => simp [act,e]
    | 2 => simp [act,e]
    | 3 => simp [act,e]
    | n+4 =>
      rw [pow_succ',pow_succ' _ (n+2),pow_succ' _ (n+1),pow_succ' _ n]
      simp [act,show n+4≠3 by omega]

/-- Precomposition by z ↦ c z preserves divisibility by z^m. -/
private theorem rescale (T : E →L[ℂ] E) (v w : E) (m : ℕ) (c : ℂ) :
    values (c • T) v w m ⊆ values T v w m := by
  rintro r ⟨p,factor,h,eq⟩
  have same : aeval T (p.comp (C c * X)) = aeval (c • T) p := by
    rw [aeval_comp,aeval_mul,aeval_C,aeval_X,←Algebra.smul_def]
  refine ⟨_,?_,same.symm ▸ h,by rw [same];exact eq⟩
  obtain ⟨q,rfl⟩ := factor
  rw [mul_comp,pow_comp,X_comp,mul_pow]
  exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _

theorem same_values (T : E →L[ℂ] E) (v w : E) (m : ℕ) {c : ℂ} (hc : c≠0) :
    values (c • T) v w m = values T v w m := by
  refine Set.Subset.antisymm (rescale _ _ _ _ _) ?_
  simpa only [inv_smul_smul₀ hc] using rescale (c • T) v w m c⁻¹

theorem scale_vector (T : E →L[ℂ] E) (v w : E) (m : ℕ) (c : ℂ) :
    reach T (c • v) w m = ‖c‖ * reach T v w m := by
  have eq : values T (c • v) w m = ‖c‖ • values T v w m := by
    ext r
    rw [Set.mem_smul_set]
    constructor
    · rintro ⟨p,d,h,rfl⟩
      refine ⟨_,⟨p,d,h,rfl⟩,?_⟩
      simp [inner_smul_left]
    · rintro ⟨_,⟨p,d,h,rfl⟩,rfl⟩
      refine ⟨p,d,h,?_⟩
      simp [inner_smul_left]
  rw [reach,eq,Real.sSup_smul_of_nonneg (norm_nonneg _)]
  rfl

private theorem bounded (T : E →L[ℂ] E) (v w : E) (m : ℕ) :
    BddAbove (values T v w m) := by
  refine ⟨‖v‖ * ‖w‖, ?_⟩
  rintro _ ⟨p,_,hp,rfl⟩
  exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right
    (((aeval T p).le_opNorm v).trans (mul_le_of_le_one_left (norm_nonneg _) hp))
    (norm_nonneg w))

/-- The forward inequality of the remark, in fact for every power m. -/
theorem forward [Nontrivial E] (T : E →L[ℂ] E) (hT : T ≠ 0) (v w : E) (m : ℕ) :
    (‖T‖^m)⁻¹ * reach T ((T^m : E →L[ℂ] E) v) w 0 ≤ reach T v w m := by
  let c : ℂ := ((‖T‖^m)⁻¹ : ℝ)
  have hpos : 0 < ‖T‖^m := pow_pos (norm_pos_iff.mpr hT) _
  have normc : ‖c‖ = (‖T‖^m)⁻¹ := by
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hpos)]
  rw [←normc,←scale_vector]
  apply csSup_le_csSup (bounded _ _ _ _)
  · exact ⟨_,0,dvd_zero _,by simp,rfl⟩
  · rintro _ ⟨p,_,le,rfl⟩
    refine ⟨C c * (p * X^m), dvd_mul_of_dvd_right (dvd_mul_left _ _) _,?_,?_⟩
    · rw [map_mul,aeval_C,←Algebra.smul_def,norm_smul,normc,map_mul,map_pow,aeval_X,
        inv_mul_le_iff₀ hpos,mul_one]
      exact (norm_mul_le _ _).trans
        (le_trans (mul_le_of_le_one_left (norm_nonneg _) le) (norm_pow_le T m))
    · rw [map_mul,aeval_C,←Algebra.smul_def,smul_apply,map_mul,map_pow,aeval_X,
        mul_apply_eq_comp,map_smul]

/-- Scaling cannot decide the direction of the comparison:
both full expressions stay the same. -/
theorem rescaling (T : E →L[ℂ] E) (v w : E) {c : ℂ} (hc : c≠0) :
    reach (c • T) v w 2 = reach T v w 2 ∧
      (‖c • T‖^2)⁻¹ * reach (c • T) (((c • T)^2 : E →L[ℂ] E) v) w 0 =
      (‖T‖^2)⁻¹ * reach T ((T^2 : E →L[ℂ] E) v) w 0 := by
  have same (x : E) (m : ℕ) : reach (c • T) x w m = reach T x w m :=
    congrArg sSup (same_values T x w m hc)
  refine ⟨same _ _,?_⟩
  rw [same,smul_pow,smul_apply,scale_vector,norm_smul,norm_pow,mul_pow,
    mul_inv_rev,←mul_assoc, mul_assoc (‖T‖^2)⁻¹,inv_mul_cancel₀ (pow_ne_zero _ (norm_ne_zero_iff.mpr hc)),mul_one]

/-- The two numbers in the remark, including the normalization. -/
theorem comparison (ha : 0<a) (at' : a≤t) (ht : t≤1) :
    ‖shift a t‖ = 1 ∧ ‖shift a t ^ 2‖ = 1 ∧ ‖shift a t ^ 3‖ = t ∧
    (‖shift a t‖^2)⁻¹ * reach (shift a t) (((shift a t)^2 : Op) (e 0)) (e 3) 0 = a ∧
    reach (shift a t) (e 0) (e 3) 2 = a/t := by
  exact ⟨norm_shift ha at' ht, norm_square ha at' ht, norm_cube ha at',
    by rw [norm_shift ha at' ht,ordinary ha at' ht];simp, modified ha at'⟩

theorem no_constant (K : ℝ) (pos : 0 ≤ K) :
    ∃ T : Op, ‖T‖ = 1 ∧ ‖T^2‖ = 1 ∧
      K * ((‖T‖^2)⁻¹ * reach T ((T^2 : Op) (e 0)) (e 3) 0) < reach T (e 0) (e 3) 2 := by
  let a := 1/(K+1)
  have ha : 0<a := by unfold a;positivity
  have le : a≤1 := by unfold a;rw [div_le_iff₀ (by positivity)];linarith
  obtain ⟨one,two,_,small,large⟩ := comparison ha le_rfl le
  refine ⟨shift a a,one,two,?_⟩
  rw [small,large,div_self ha.ne']
  unfold a
  rw [←mul_div_assoc, div_lt_iff₀ (by positivity)]
  linarith

theorem indistinguishable (a s t : ℝ) (p : ℂ[X]) :
    ⟪aeval (shift a s) p (e 0), e 3⟫_ℂ = ⟪aeval (shift a t) p (e 0), e 3⟫_ℂ := by
  unfold e
  rw [EuclideanSpace.inner_single_right,EuclideanSpace.inner_single_right]
  exact congrArg (fun z : ℂ => 1 * star z) ((moment a s p).trans (moment a t p).symm)

theorem concrete :
    let A := shift (1/2) (1/2)
    let B := shift (1/2) 1
    reach A ((A^2 : Op) (e 0)) (e 3) 0 = 1/2 ∧
    reach B ((B^2 : Op) (e 0)) (e 3) 0 = 1/2 ∧
    reach A (e 0) (e 3) 2 = 1 ∧ reach B (e 0) (e 3) 2 = 1/2 := by
  have h : (0:ℝ)<1/2 := by norm_num
  have k : (1:ℝ)/2 ≤ 1 := by norm_num
  exact ⟨ordinary h le_rfl k,ordinary h k le_rfl,
    (modified h le_rfl).trans (div_self h.ne'),(modified h k).trans (div_one _)⟩

end LastLink
