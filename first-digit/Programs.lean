import Mathlib.Computability.Halting
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
A. M. Turing's correction, pp. 545–546, in a modern code model.
The event is halting on input 0. The unit of time is the bounded
evaluator's fuel index, not a literal 1936 tape step. n starts at 0;
the source uses the positive stages. All endpoints here are dyadic.
-/
namespace FirstDigit
open Nat.Partrec (Code)
open Nat.Partrec.Code

def seen (c : Code) (n : ℕ) : Bool := (evaln n c 0).isSome

def first (c : Code) (n : ℕ) : ℕ :=
  Nat.rec (motive := fun _ => ℕ) 0 (fun j m => cond (seen c j) m (j+1)) n

/-- Code for both rational endpoints. The decoder below uses only
halving, addition and subtraction. -/
abbrev Packet := ℕ × Bool × ℕ
def packet (c : Code) (n : ℕ) : Packet := (n,seen c n,first c n)
def unit (n : ℕ) : ℚ := (1/2 : ℚ)^n
def center (p : Packet) : ℚ := 1/2 - if p.2.1 then unit p.2.2 / 8 else 0
def lo (p : Packet) : ℚ := center p - unit p.1 / 4
def hi (p : Packet) : ℚ := center p + unit p.1 / 4

theorem seen_prim : Primrec₂ seen := by
  apply Primrec₂.mk
  exact Primrec.option_isSome.comp
    (primrec_evaln.comp ((Primrec.snd.pair Primrec.fst).pair (Primrec.const 0)))

theorem first_prim : Primrec₂ first := by
  let step := fun c : Code => fun jm : ℕ × ℕ => cond (seen c jm.1) jm.2 jm.1.succ
  have h : Primrec₂ step := Primrec₂.mk
    (Primrec.cond (seen_prim.comp Primrec.fst (Primrec.fst.comp Primrec.snd))
      (Primrec.snd.comp Primrec.snd) (Primrec.succ.comp (Primrec.fst.comp Primrec.snd)))
  exact Primrec.nat_rec (Primrec.const 0) h

def Describes (f : Code → Code) : Prop :=
  ∀ c n, eval (f c) n = Part.some (Encodable.encode (packet c n))

/-- A uniform compiler for the interval generators. -/
theorem description : ∃ f, Computable f ∧ Describes f := by
  have hp : Primrec (fun p : Code × ℕ => packet p.1 p.2) :=
    Primrec.snd.pair ((seen_prim.comp .fst .snd).pair (first_prim.comp .fst .snd))
  let recode := fun n : ℕ => (Denumerable.ofNat Code n.unpair.1, n.unpair.2)
  have hr : Primrec recode :=
    ((Primrec.ofNat Code).comp (Primrec.fst.comp Primrec.unpair)).pair
      (Primrec.snd.comp Primrec.unpair)
  have gen := (Primrec.encode.comp (hp.comp hr)).to_comp
  obtain ⟨g,hg⟩ := exists_code.mp (Partrec.nat_iff.mp gen.partrec)
  refine ⟨fun c => curry g (Encodable.encode c),
    (primrec₂_curry.comp (Primrec.const g) Primrec.encode).to_comp,?_⟩
  intro c n
  rw [eval_curry,hg]
  simp [recode,Denumerable.ofNat_encode]

theorem ever_iff (c : Code) :
    (∃ n, seen c n = true) ↔ (eval c 0).Dom := by
  simp only [seen, Option.isSome_iff_exists, Part.dom_iff_mem, evaln_complete]
  exact exists_comm

theorem up {c : Code} {n m : ℕ} (h : n ≤ m) (a : seen c n = true) :
    seen c m = true := by
  obtain ⟨x,hx⟩ := Option.isSome_iff_exists.mp a
  exact Option.isSome_iff_exists.mpr ⟨x,evaln_mono (x:=x) h hx⟩

theorem noneYet (c : Code) (n : ℕ) (h : seen c n = false) : first c n = n := by
  cases n with
  | zero => rfl
  | succ n =>
    have hn : seen c n = false := by
      cases ht : seen c n
      · rfl
      · have := up (Nat.le_succ n) ht
        simp [h] at this
    simp [first, hn]

theorem atFirst (c : Code) (ex : ∃ n, seen c n = true) (n : ℕ) :
    first c n = min n (Nat.find ex) := by
  induction n with
  | zero => simp [first]
  | succ n ih =>
    rw [show first c (n+1) = cond (seen c n) (first c n) (n+1) by rfl,ih]
    cases h : seen c n with
    | true =>
      have hle := Nat.find_min' ex h
      simp [min_eq_right hle,min_eq_right (by omega : n+1 ≥ Nat.find ex)]
    | false =>
      have lt : n < Nat.find ex := by
        by_contra! a
        have := up a (Nat.find_spec ex)
        simp [h] at this
      simp [min_eq_left (by omega : n+1 ≤ Nat.find ex)]

noncomputable def target (c : Code) : ℚ := by
  classical
  exact if ex : ∃ n, seen c n = true then 1/2 - unit (Nat.find ex)/8 else 1/2

theorem after_hit (c : Code) (n : ℕ) (h : seen c n = true) :
    center (packet c n) = target c := by
  have ex : ∃ j, seen c j = true := ⟨n,h⟩
  have le := Nat.find_min' ex h
  simp [target, dif_pos ex, center, packet, h, atFirst c ex, min_eq_right le]

theorem unit_pos (n : ℕ) : 0 < unit n := by unfold unit; positivity
theorem unit_next (n : ℕ) : unit (n+1) = unit n / 2 := by
  unfold unit; rw [pow_succ]; ring

theorem center_step (c : Code) (n : ℕ) :
    let d := center (packet c (n+1)) - center (packet c n)
    d = 0 ∨ d = -unit n / 16 := by
  dsimp only
  cases h : seen c n with
  | true =>
    left
    rw [after_hit c n h,after_hit c _ (up (Nat.le_succ n) h),sub_self]
  | false =>
    have h' : first c (n+1) = n+1 := by simp [first,h]
    cases hn : seen c (n+1) <;> simp [center,packet,h,h',hn,unit_next]
    right; ring

theorem nested (c : Code) (n : ℕ) :
    lo (packet c n) < lo (packet c (n+1)) ∧
    lo (packet c (n+1)) < hi (packet c (n+1)) ∧
    hi (packet c (n+1)) < hi (packet c n) ∧
    hi (packet c n) - lo (packet c n) < unit n := by
  unfold lo hi
  simp only [show ∀ j, (packet c j).1 = j from fun _ => rfl,unit_next]
  rcases center_step c n with h|h <;> constructor <;> first | linarith [unit_pos n] | (refine ⟨?_,?_,?_⟩ <;> linarith [unit_pos n])

theorem inside (c : Code) (n : ℕ) :
    lo (packet c n) < target c ∧ target c < hi (packet c n) := by
  unfold lo hi
  rw [show (packet c n).1 = n by rfl]
  cases h : seen c n with
  | true =>
    rw [after_hit c n h]
    constructor <;> linarith [unit_pos n]
  | false =>
    have eq : center (packet c n) = 1/2 := by simp [center,packet,h]
    rw [eq]
    by_cases ex : ∃ m, seen c m = true
    · have hlt : n < Nat.find ex := by
        by_contra! bad
        have := up bad (Nat.find_spec ex)
        simp [h] at this
      have hpow : unit (Nat.find ex) ≤ unit n :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) hlt.le
      rw [target,dif_pos ex]
      constructor <;> linarith [unit_pos n,unit_pos (Nat.find ex)]
    · rw [target,dif_neg ex]
      constructor <;> linarith [unit_pos n]

theorem dyadic (c : Code) :
    target c = 1/2 ∨ ∃ m, target c = 1/2 - 1/(2:ℚ)^(m+3) := by
  unfold target
  split
  · rename_i h
    right
    refine ⟨Nat.find h,?_⟩
    simp only [unit,div_pow,one_pow,pow_add]
    ring
  · exact Or.inl rfl

theorem first_bit (c : Code) : target c < 1/2 ↔ (eval c 0).Dom := by
  rw [← ever_iff]
  unfold target
  split
  · rename_i h
    exact iff_of_true (by linarith [unit_pos (Nat.find h)]) h
  · rename_i h
    simp [h]

/-- Even on this guaranteed family a partial reader cannot always return
true for a first binary 0 and false for a first binary 1. -/
theorem no_program_reader (f : Code → Code) (hf : Computable f) (_ : Describes f) :
    ¬ ∃ r : Code →. Bool, Partrec r ∧
      ∀ c, r (f c) = Part.some (decide (target c < 1/2)) := by
  rintro ⟨r,h,ok⟩
  have hb : Computable fun c => decide (target c < 1/2) :=
    (h.comp hf).of_eq ok
  apply ComputablePred.halting_problem 0
  exact (show ComputablePred (fun c => target c < 1/2) from
    ⟨inferInstance, hb⟩).of_eq first_bit

#print axioms seen_prim
#print axioms first_prim
#print axioms description
#print axioms ever_iff
#print axioms after_hit
#print axioms nested
#print axioms inside
#print axioms dyadic
#print axioms first_bit
#print axioms no_program_reader
end FirstDigit
