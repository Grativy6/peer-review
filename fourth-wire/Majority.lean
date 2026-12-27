import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! One output in von Neumann's Figure 26. The first three flags are
errors relative to one intended bit. The last flag inverts the majority.
All probabilities are exact real masses on sixteen points. -/
noncomputable section
namespace Voter

abbrev Table := Bool → Bool → Bool → Bool → ℝ

def total (w : Table) : ℝ :=
  let pair := fun a b c => w a b c false + w a b c true
  let row := fun a b => pair a b false + pair a b true
  row false false + row false true + row true false + row true true

def Law (w : Table) : Prop := (∀ a b c v, 0 ≤ w a b c v) ∧ total w = 1

def vote (a b c : Bool) : Bool := (a && b) || (a && c) || (b && c)
def wrong (a b c v : Bool) : Bool := (vote a b c) ^^ v

theorem truth (u a b c v : Bool) :
    ((vote (a ^^ u) (b ^^ u) (c ^^ u) ^^ v) ^^ u) = wrong a b c v := by
  cases u <;> cases a <;> cases b <;> cases c <;> cases v <;> rfl

def risk (w : Table) : ℝ :=
  total fun a b c v => if wrong a b c v then w a b c v else 0

def mass (p : ℝ) (a : Bool) := if a then p else 1-p
def product (x y z e : ℝ) : Table :=
  fun a b c v => mass x a * mass y b * mass z c * mass e v

theorem product_total (x y z e : ℝ) : total (product x y z e) = 1 := by
  simp [total,product,mass]
  ring

theorem mass_ok {x : ℝ} (h : 0 ≤ x) (h' : x ≤ 1) (a : Bool) :
    0 ≤ mass x a := by cases a <;> simp [mass,h,h']

theorem product_law {x y z e : ℝ}
    (x0 : 0 ≤ x) (x1 : x ≤ 1) (y0 : 0 ≤ y) (y1 : y ≤ 1)
    (z0 : 0 ≤ z) (z1 : z ≤ 1) (e0 : 0 ≤ e) (e1 : e ≤ 1) :
    Law (product x y z e) :=
  ⟨fun a b c v => mul_nonneg (mul_nonneg (mul_nonneg (mass_ok x0 x1 a)
    (mass_ok y0 y1 b)) (mass_ok z0 z1 c)) (mass_ok e0 e1 v),product_total ..⟩

def majorityRate (x y z : ℝ) : ℝ := x*y+x*z+y*z-2*x*y*z
def formula (p e : ℝ) : ℝ := e+(1-2*e)*(3*p^2-2*p^3)

theorem independent (x y z e : ℝ) :
    risk (product x y z e) = e+(1-2*e)*majorityRate x y z := by
  simp [risk,total,wrong,vote,product,mass,majorityRate]
  ring

theorem equation_nine (p e : ℝ) : risk (product p p p e) = formula p e := by
  rw [independent]
  unfold majorityRate formula
  ring

theorem mono_majority {x y z p : ℝ} (x0 : 0 ≤ x) (y0 : 0 ≤ y) (z0 : 0 ≤ z)
    (xp : x ≤ p) (yp : y ≤ p) (zp : z ≤ p) (hp : p ≤ 1) :
    majorityRate x y z ≤ majorityRate p p p := by
  have inc {a b u v : ℝ} (ab : a ≤ b) (u0 : 0 ≤ u) (u1 : u ≤ 1)
      (v0 : 0 ≤ v) (v1 : v ≤ 1) : majorityRate a u v ≤ majorityRate b u v := by
    have q := mul_nonneg (sub_nonneg.mpr ab) (add_nonneg
      (mul_nonneg u0 (sub_nonneg.mpr v1)) (mul_nonneg v0 (sub_nonneg.mpr u1)))
    unfold majorityRate
    linarith
  have rot (a b c : ℝ) : majorityRate a b c = majorityRate b c a := by
    unfold majorityRate;ring
  calc
    _ ≤ majorityRate p y z := inc xp y0 (yp.trans hp) z0 (zp.trans hp)
    _ = majorityRate y z p := rot ..
    _ ≤ majorityRate p z p := inc yp z0 (zp.trans hp) (x0.trans xp) hp
    _ = majorityRate z p p := rot ..
    _ ≤ _ := inc zp (x0.trans xp) hp (x0.trans xp) hp

theorem upper {x y z p e : ℝ} (x0 : 0 ≤ x) (y0 : 0 ≤ y) (z0 : 0 ≤ z)
    (xp : x ≤ p) (yp : y ≤ p) (zp : z ≤ p) (hp : p ≤ 1) (he : e ≤ 1/2) :
    risk (product x y z e) ≤ formula p e := by
  rw [← equation_nine,independent,independent]
  exact add_le_add_right (mul_le_mul_of_nonneg_left
    (mono_majority x0 y0 z0 xp yp zp hp) (by linarith)) _

theorem improves {p e : ℝ} (hp : p < 1/2) :
    formula p e < p ↔ e < (1-2*e)*p*(1-p) := by
  have id : p - formula p e = (1-2*p)*((1-2*e)*p*(1-p)-e) := by
    unfold formula;ring
  rw [← sub_pos,id,mul_pos_iff_of_pos_left (by linarith : (0:ℝ) < 1-2*p),sub_pos]

theorem one_sixth {e : ℝ} (he : 0 ≤ e) (he' : e ≤ 1/2) :
    (∃ p, 0 ≤ p ∧ p < (1:ℝ)/2 ∧ formula p e < p) ↔ e < 1/6 := by
  constructor
  · rintro ⟨p,_,hp,h⟩
    have q := (improves hp).mp h
    have a := mul_nonneg (by linarith : 0 ≤ 1-2*e) (sq_nonneg (1-2*p))
    linarith
  · intro h
    let p := (1+6*e)/4
    have hp : p < 1/2 := by unfold p;linarith
    refine ⟨p,by unfold p;linarith,hp,(improves hp).mpr ?_⟩
    have a := mul_pos (by linarith : 0 < 1-6*e)
      (by nlinarith [sq_nonneg e] : 0 < 3+8*e-12*e^2)
    unfold p
    linarith

#print axioms truth
#print axioms product_law
#print axioms independent
#print axioms equation_nine
#print axioms upper
#print axioms improves
#print axioms one_sixth
end Voter
