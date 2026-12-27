import Finish

/-! An exact test on one 100-report window. Both plans keep the same
172 signs. Bit zero of the packed integer is the first sign. -/
namespace Tail.Tape
def word (i : ℕ) := Nat.testBit 2026495763046178577618017973414631152360882640695989 i
def early (b : Bool) (i : ℕ) :=
  if i < 172 then word i else if i = 172 then true else if i = 173 then false else b
def plan (i : ℕ) := if i < 172 then word i else decide (172 < i)

def paid (w : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | n+1 => 3*paid w n + if w n then 2^(n+1) else 0

noncomputable section
theorem position (w : ℕ → Bool) (k : ℕ) :
    center w k = (2*(paid w k : ℝ) + 2*2^k)/3^k - 2 := by
  induction k with
  | zero => simp [paid,center]
  | succ k ih =>
    rw [center_step,ih,paid]
    cases w k <;> simp [delta,scale,div_pow,pow_succ] <;> field_simp <;> ring

def left : ℝ := 1/2 - 1/2^102
def right : ℝ := 1/2 + 1/2^102
def Works (w : ℕ → Bool) (k : ℕ) :=
  ∀ x : ℝ, left ≤ x → x ≤ right → Finishes w k x

def test (p k : ℕ) : Prop :=
  2*p*2^102 + 3^k ≤ 5*2^101*3^k ∧ (5*2^101+1)*3^k ≤ (2*p+4*2^k)*2^102

theorem arithmetic (w : ℕ → Bool) (k : ℕ) : Works w k ↔ test (paid w k) k := by
  have lr : left ≤ right := by norm_num [left,right]
  have eq : Works w k ↔ center w k - 2*scale k ≤ left ∧ right ≤ center w k + 2*scale k := by
    simp only [Works,finish_iff,abs_le]
    constructor
    · intro h; constructor <;> linarith [(h _ le_rfl lr).1,(h _ lr le_rfl).2]
    · rintro ⟨a,b⟩ x hx hx'; constructor <;> linarith
  rw [eq,position]
  let p := paid w k
  have casts : test p k ↔
      2*(p:ℝ)*2^102 + 3^k ≤ 5*2^101*3^k ∧
      (5*2^101+1)*3^k ≤ (2*(p:ℝ)+4*2^k)*2^102 := by
    unfold test
    norm_cast
  rw [casts]
  unfold left right scale
  rw [div_pow]
  have a : (0 : ℝ) < 3^k := by positivity
  constructor <;> rintro ⟨b,c⟩ <;> constructor <;> field_simp at * <;> linarith

theorem early_ok : Works (early false) 174 := by
  rw [arithmetic]
  unfold test
  decide +kernel

theorem blocked (b : Bool) : ¬ Works (early b) 175 := by
  rw [arithmetic]
  unfold test
  cases b <;> decide +kernel

theorem planned : Works plan 176 := by
  rw [arithmetic]
  unfold test
  decide +kernel

theorem too_far (w : ℕ → Bool) : ¬ Works w 177 := by
  intro h
  have lr : left ≤ right := by norm_num [left,right]
  have a := (abs_le.mp ((finish_iff w 177 left).mp (h _ le_rfl lr))).1
  have b := (abs_le.mp ((finish_iff w 177 right).mp (h _ lr le_rfl))).2
  have narrow : 4*scale 177 < right-left := by norm_num [scale,left,right]
  linarith

theorem same_start : (∀ i < 172, early false i = plan i) ∧ early false 172 ≠ plan 172 := by
  exact ⟨fun i hi => by simp [early,plan,hi],by decide⟩

#print axioms position
#print axioms arithmetic
#print axioms early_ok
#print axioms blocked
#print axioms planned
#print axioms too_far
#print axioms same_start
end
end Tail.Tape
