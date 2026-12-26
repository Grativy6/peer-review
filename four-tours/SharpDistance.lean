import FourTours

/-! On a finite space, total variation is the largest absolute probability
gap of an event. Bound every event, then exhibit one attaining the bound. -/
noncomputable section
namespace GridCheck

open Finset

def mass (p : Word → ℝ) (s : Finset Word) : ℝ := ∑ w ∈ s, p w

def deviation (p : Word → ℝ) (s : Finset Word) := |mass p s - mass uniform s|

private def Q (a b c : ℤ) (w : Word) : ℝ :=
  let x : ℝ := X w
  x * (x - a) * (x - b) * (x - c)

private theorem cost (a b c : Word) (w : Word) : |Q (X a) (X b) (X c) w| ≤ 165888 := by
  have size (i : Word) : |(X i:ℝ)| ≤ 12 := by
    rw [abs_le]
    exact_mod_cast range_X i
  have diff (j : Word) : |(X w:ℝ)-X j| ≤ 24 :=
    (abs_sub _ _).trans ((add_le_add (size w) (size j)).trans (by norm_num))
  simp only [Q,abs_mul]
  exact (mul_le_mul (mul_le_mul (mul_le_mul (size w) (diff a) (abs_nonneg _) (by norm_num))
    (diff b) (abs_nonneg _) (by norm_num)) (diff c) (abs_nonneg _) (by norm_num)).trans
    (by norm_num)

variable {p : Word → ℝ} {s : Finset Word}

private theorem forced (h : Pass p) (a b c : ℤ) :
    3 ≤ |∑ w, p w * Q a b c w| := by
  have split : ∑ w, p w * Q a b c w =
      moment p 4 - ((a:ℝ)+b+c) * moment p 3 +
      (((a:ℝ)*b+a*c+b*c)) * moment p 2 - ((a:ℝ)*b*c) * moment p 1 := by
    simp only [moment,mul_sum,←sum_sub_distrib,←sum_add_distrib]
    exact sum_congr rfl fun i _ => by unfold Q;ring
  rw [split,h.one,h.two,h.three,h.four]
  have odd : 3 ≤ |(105:ℤ)+(a*b+a*c+b*c)*6| := by
    rw [le_abs]
    omega
  simp only [mul_zero,sub_zero]
  exact_mod_cast odd

theorem outside_three (h : Pass p) (small : s.card≤3) :
    3 ≤ 165888 * mass p sᶜ := by
  obtain ⟨u,su,_,hu⟩ := exists_subsuperset_card_eq (subset_univ s) small
    (by rw [card_univ,count,N];decide)
  obtain ⟨a,b,c,_,_,_,rfl⟩ := card_eq_three.mp hu
  let f (w : Word) := p w * Q (X a) (X b) (X c) w
  have cancel : ∑ w ∈ s, f w = 0 := by
    apply sum_eq_zero
    intro i hi
    have mem := su hi
    simp only [mem_insert,mem_singleton] at mem
    rcases mem with rfl | rfl | rfl <;> simp [f,Q]
  have key := forced h (X a) (X b) (X c)
  change 3 ≤ |∑ w, f w| at key
  rw [←sum_add_sum_compl s f,cancel,zero_add] at key
  apply (key.trans (abs_sum_le_sum_abs f (sᶜ))).trans
  rw [mass,mul_sum]
  apply sum_le_sum
  intro w _
  rw [show f w=p w * Q (X a) (X b) (X c) w by rfl,abs_mul,abs_of_nonneg (h.nonneg w),
    mul_comm 165888]
  exact mul_le_mul_of_nonneg_left (cost a b c w) (h.nonneg w)

theorem support_min (h : Pass p) (all : mass p s = 1) : 4 ≤ s.card := by
  by_contra! few
  have gap := outside_three h (show s.card≤3 by omega)
  have total := sum_add_sum_compl s p
  unfold mass at *
  linarith only [total,h.mass,all,gap]

theorem uniform_mass (s : Finset Word) : mass uniform s = (s.card:ℝ)/N := by
  simp [mass,uniform,nsmul_eq_mul,div_eq_mul_inv]

private theorem positive (h : Pass p) (s : Finset Word) :
    mass p s - mass uniform s ≤ 1 - 4/(N:ℝ) := by
  have total : mass p s + mass p sᶜ = 1 := (sum_add_sum_compl s p).trans h.mass
  rw [uniform_mass]
  unfold N
  by_cases small : s.card≤3
  · have leak := outside_three h small
    have nn : (0:ℝ) ≤ s.card := by positivity
    norm_num
    linarith only [leak,total,nn]
  · have ge : (4:ℝ) ≤ s.card := by exact_mod_cast (show 4≤s.card by omega)
    have nn : 0≤ mass p sᶜ := sum_nonneg (fun i _ => h.nonneg i)
    norm_num
    linarith only [ge,nn,total]

theorem maximum (h : Pass p) (s : Finset Word) :
    deviation p s ≤ 1 - 4/(N:ℝ) := by
  have tot : mass p s + mass p sᶜ = 1 := (sum_add_sum_compl s p).trans h.mass
  have fairtot : mass uniform s + mass uniform sᶜ = 1 :=
    (sum_add_sum_compl s uniform).trans fair.mass
  exact abs_le.mpr ⟨by linarith only [positive h (sᶜ),tot,fairtot],positive h s⟩

theorem sharp : Pass four ∧ chosen.card=4 ∧ mass four chosen = 1 ∧
    deviation four chosen = 1 - 4/(N:ℝ) := by
  refine ⟨counterfeit,size_chosen,concentrated,?_⟩
  rw [deviation,show mass four chosen=1 from concentrated,uniform_mass,size_chosen]
  norm_num [N]

end GridCheck
