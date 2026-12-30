import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! Repeated readings of a fair hidden sign. Each independent reading is correct
with probability 4/5. Store both likelihoods with their common denominator removed.
The list retains multiplicity, even when the same pair occurs several times. -/
namespace EchoBox
noncomputable section
abbrev Report := ℝ × ℝ

def extendReports : List Report → List Report
  | [] => []
  | (u,v)::xs => (4*u,v)::(u,4*v)::extendReports xs

def reports : ℕ → List Report
  | 0 => [(1,1)]
  | n+1 => extendReports (reports n)

def total (g : Report → ℝ) : List Report → ℝ
  | [] => 0
  | z::xs => g z + total g xs

def weight (z : Report) := (z.1+z.2)/2
def signal (z : Report) := (z.1-z.2)/(z.1+z.2)
def signedRow (z : Report) := weight z * signal z
def squareRow (z : Report) := weight z * signal z ^ 2
def lostRow (z : Report) := 2*z.1*z.2/(z.1+z.2)
def mean (n : ℕ) := total signedRow (reports n) / 5^n
def energy (n : ℕ) := total squareRow (reports n) / 5^n

def Legal (n : ℕ) (z : Report) := 0 < z.1 ∧ 0 < z.2 ∧ z.1*z.2 = 4^n

private theorem extend_legal (n : ℕ) (xs : List Report) (h : ∀ z ∈ xs, Legal n z) :
    ∀ z ∈ extendReports xs, Legal (n+1) z := by
  induction xs with
  | nil => simp [extendReports]
  | cons z xs ih =>
    obtain ⟨u,v⟩ := z
    obtain ⟨a,b,c⟩ := h (u,v) (by simp)
    change 0 < u at a
    change 0 < v at b
    change u*v = 4^n at c
    intro z hz
    simp only [extendReports,List.mem_cons] at hz
    rcases hz with rfl|rfl|q
    · exact ⟨mul_pos (by norm_num) a,b,by dsimp; rw [pow_succ,← c];ring⟩
    · exact ⟨a,mul_pos (by norm_num) b,by dsimp; rw [pow_succ,← c];ring⟩
    exact ih (fun z hz => h z (List.mem_cons_of_mem _ hz)) _ q

theorem state_invariant (n : ℕ) : ∀ z ∈ reports n, Legal n z := by
  induction n with
  | zero => simp [reports,Legal]
  | succ n ih => exact extend_legal n _ ih

private theorem step (xs : List Report) :
    total Prod.fst (extendReports xs) = 5*total Prod.fst xs ∧
    total Prod.snd (extendReports xs) = 5*total Prod.snd xs ∧
    total (fun _ => 1) (extendReports xs) = 2*total (fun _ => 1) xs := by
  induction xs with
  | nil => simp [total,extendReports]
  | cons z xs ih =>
    obtain ⟨a,b,c⟩ := ih
    simp only [extendReports,total,a,b,c]
    constructor
    · ring
    constructor <;> ring

theorem column_masses (n : ℕ) :
    total Prod.fst (reports n) = 5^n ∧ total Prod.snd (reports n) = 5^n ∧
    total (fun _ => 1) (reports n) = 2^n := by
  induction n with
  | zero => simp [reports,total]
  | succ n ih =>
    obtain ⟨a,b,c⟩ := step (reports n)
    simp only [reports,a,b,c,ih.1,ih.2.1,ih.2.2,pow_succ']
    exact ⟨trivial,trivial,trivial⟩

theorem row_account (n : ℕ) (z : Report) (h : Legal n z) :
    signedRow z = (z.1-z.2)/2 ∧ squareRow z + lostRow z = weight z ∧
    0 < lostRow z ∧ lostRow z ≤ 2^n := by
  rcases h with ⟨u,v,e⟩
  have d : 0 < z.1 + z.2 := by positivity
  have sq : ((2:ℝ)^n)^2 = 4^n := by rw [← pow_mul,mul_comm,pow_mul]; norm_num
  have a : 2*2^n ≤ z.1+z.2 := by
    apply le_of_sq_le_sq _ d.le
    rw [mul_pow,sq,← e]
    nlinarith [sq_nonneg (z.1-z.2)]
  unfold signedRow squareRow lostRow weight signal
  refine ⟨by field_simp,by field_simp;ring,by positivity,?_⟩
  rw [div_le_iff₀ d]
  linarith only [mul_le_mul_of_nonneg_left a (show 0 ≤ (2:ℝ)^n by positivity),e,sq]

theorem accounting (n : ℕ) (xs : List Report) (h : ∀ z ∈ xs, Legal n z) :
    total weight xs = (total Prod.fst xs + total Prod.snd xs)/2 ∧
    total signedRow xs = (total Prod.fst xs - total Prod.snd xs)/2 ∧
    total squareRow xs + total lostRow xs = total weight xs ∧
    0 ≤ total lostRow xs ∧ total lostRow xs ≤ total (fun _ => 1) xs * 2^n ∧
    (xs ≠ [] → 0 < total lostRow xs) := by
  induction xs with
  | nil => simp [total]
  | cons z xs ih =>
    obtain ⟨a,b,c,d,e,_⟩ := ih (fun t ht => h t (List.mem_cons_of_mem _ ht))
    obtain ⟨i,j,k,l⟩ := row_account n z (h z (by simp))
    have f : weight z = (z.1+z.2)/2 := rfl
    simp only [total,ne_eq,List.cons_ne_nil,not_false_eq_true,true_implies]
    refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> linarith

theorem mixture_mass (n : ℕ) : total weight (reports n) = 5^n := by
  rw [(accounting n _ (state_invariant n)).1,(column_masses n).1,(column_masses n).2.1]
  ring

theorem mean_zero (n : ℕ) : mean n = 0 := by
  rw [mean,(accounting n _ (state_invariant n)).2.1,(column_masses n).1,
    (column_masses n).2.1,sub_self,zero_div,zero_div]

theorem lost_bounds (n : ℕ) : 0 < total lostRow (reports n) ∧ total lostRow (reports n) ≤ 4^n := by
  obtain ⟨_,_,_,_,hi,lo⟩ := accounting n _ (state_invariant n)
  have nz : reports n ≠ [] := by
    intro h
    have t := mixture_mass n
    rw [h,total] at t
    exact (ne_of_lt (by positivity : 0 < (5:ℝ)^n)) t
  rw [(column_masses n).2.2,← mul_pow, show (2:ℝ)*2=4 by norm_num] at hi
  exact ⟨lo nz,hi⟩

theorem energy_strict (n : ℕ) : 1-(4/5:ℝ)^n ≤ energy n ∧ energy n < 1 := by
  have hp : 0 < (5:ℝ)^n := by positivity
  have eq := (accounting n _ (state_invariant n)).2.2.1
  rw [mixture_mass] at eq
  obtain ⟨p,b⟩ := lost_bounds n
  unfold energy
  rw [div_pow,le_div_iff₀ hp,div_lt_iff₀ hp,sub_mul,div_mul_cancel₀ _ hp.ne']
  constructor <;> linarith

theorem energy_bounds (n : ℕ) : 1-(4/5:ℝ)^n ≤ energy n ∧ energy n ≤ 1 :=
  ⟨(energy_strict n).1,(energy_strict n).2.le⟩

#print axioms state_invariant
#print axioms column_masses
#print axioms mixture_mass
#print axioms row_account
#print axioms mean_zero
#print axioms lost_bounds
#print axioms energy_strict
#print axioms energy_bounds
end
end EchoBox
