import Channel
import Mathlib.Data.Fintype.Prod

namespace Pentagon
open Function

/-- false goes forward two positions, true goes backward two. -/
def pattern (s : Bool) (b i : L) := if s then b-shannon i else b+shannon i

lemma first_choices : ∀ b y : L, ¬Near b y → ∃ s : Bool, y = pattern s b 1 := by
  decide +kernel

lemma forced : ∀ (s : Bool) (b i x : L),
    ¬Near (pattern s b (i+1)) x → x ≠ pattern s b i → x = pattern s b (i+2) := by
  decide +kernel

theorem patterns_work : ∀ s b, Exact id (pattern s b) := by
  unfold Exact
  decide +kernel

theorem unique_parameter (u v : Bool × L)
    (h : pattern u.1 u.2 = pattern v.1 v.2) : u = v := by
  have pin : ∀ i j : Bool × L,
      pattern i.1 i.2 0 = pattern j.1 j.2 0 →
      pattern i.1 i.2 1 = pattern j.1 j.2 1 → i = j := by decide +kernel
  exact pin u v (congrFun h 0) (congrFun h 1)

theorem ten_parameters : Fintype.card (Bool × L) = 10 := by simp [L]

/-- Once the first coordinate has been used to label the message,
the first step determines all later ones. -/
theorem shape (f : L → L) (h : Exact id f) : ∃ s b, f = pattern s b := by
  have inj := (each_used id f h rfl).2.1
  have dis (i j : L) (hne : i ≠ j) (hij : Near i j) : ¬ Near (f i) (f j) :=
    fun c => hne (h i j hij c)
  obtain ⟨s,h1⟩ := first_choices _ _ (dis 0 1 (by decide) (by decide))
  have h0 : f 0 = pattern s (f 0) 0 :=
    (show ∀ (t : Bool) (b : L), b = pattern t b 0 by decide) s _
  have step (i : L) (p : f i = pattern s (f 0) i)
      (q : f (i+1) = pattern s (f 0) (i+1)) :
      f (i+2) = pattern s (f 0) (i+2) := by
    apply forced
    · rw [← q]
      exact dis _ _ ((show ∀ t : L, t+1 ≠ t+2 by decide) i)
        ((show ∀ t : L, Near (t+1) (t+2) by decide +kernel) i)
    · rw [← p]
      exact inj.ne ((show ∀ t : L, t+2 ≠ t by decide) i)
  have h2 : f 2 = pattern s (f 0) 2 := step 0 h0 h1
  have h3 : f 3 = pattern s (f 0) 3 := step 1 h1 h2
  have h4 : f 4 = pattern s (f 0) 4 := step 2 h2 h3
  refine ⟨s,f 0,?_⟩
  funext i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact h4

theorem all_codes {M : Type} [Fintype M] (a b : M → L) (h : Exact a b)
    (five : Fintype.card M = 5) :
    ∃ (order : M ≃ L) (s : Bool) (t : L),
      (∀ i, a i = order i) ∧ ∀ i, b i = pattern s t (order i) := by
  let order := Equiv.ofBijective a (each_used a b h five).1
  have f (i : L) : a (order.symm i) = i := order.apply_symm_apply i
  have h' : Exact id (b ∘ order.symm) := by
    intro i j p q
    apply order.symm.injective
    apply h
    · rw [f,f]; exact p
    · exact q
  obtain ⟨s,t,e⟩ := shape _ h'
  exact ⟨order,s,t,fun _ => rfl,fun i => by simpa using congrFun e (order i)⟩

/-- Reflect the output EDGE as well as the input. The +1 matters. -/
def push (s : Bool) (b z : L) := if s then b+1-z else z+b
def pull (s : Bool) (b z : L) := if s then b+1-z else z-b

theorem normalize_read : ∀ s b i z,
    Hear (pattern s b i) z ↔ Hear (shannon i) (pull s b z) := by decide +kernel

theorem restore_read : ∀ s b i z,
    Hear (pattern s b i) (push s b z) ↔ Hear (shannon i) z := by decide +kernel

#print axioms all_codes
#print axioms patterns_work
#print axioms unique_parameter
#print axioms ten_parameters
#print axioms normalize_read
#print axioms restore_read
end Pentagon
