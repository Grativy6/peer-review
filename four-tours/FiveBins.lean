import FourTours

/-! A finite integer obstruction. All five candidate bin locations are
considered, including those with a zero count. The first three forced
multiplicities already exclude every candidate for both printed panels. -/
namespace GridCheck

structure Sums where
  s1 : ℤ
  s2 : ℤ
  s3 : ℤ
  s4 : ℤ

def panelA : Sums := ⟨20,1092,674,19848⟩
def panelB : Sums := ⟨-5,1055,67,16127⟩

def poly (b c d e x : ℤ) := (x-b)*(x-c)*(x-d)*(x-e)

def total (s : Sums) (b c d e : ℤ) :=
  s.s4 - (b+c+d+e)*s.s3 + (b*c+(b+c)*(d+e)+d*e)*s.s2 -
    (b*c*(d+e)+d*e*(b+c))*s.s1 + b*c*d*e*200

def possible (s : Sums) (a b c d e : ℤ) : Bool :=
  let q := poly b c d e a
  let r := total s b c d e
  r%q == 0 && decide (0 ≤ r*q)

def reject (s : Sums) (a b c d e : ℤ) :=
  !(possible s a b c d e && possible s b a c d e && possible s c a b d e)

def between (lo hi : ℕ) (P : ℕ → Bool) :=
  (List.range (hi+1-lo)).all fun i => P (lo+i)

def after (s : Sums) (a : ℕ) :=
  between (a+1) 21 fun b =>
    between (b+1) 22 fun c =>
      between (c+1) 23 fun d =>
        between (d+1) 24 fun e =>
          reject s (a-12:ℤ) (b-12:ℤ) (c-12:ℤ) (d-12:ℤ) (e-12:ℤ)

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem tests (a : Fin 21) :
    after panelA a.val=true ∧ after panelB a.val=true := by
  fin_cases a <;> as_aux_lemma => decide +kernel

private theorem specialize {l h : ℕ} {P : ℕ → Bool} (ok : between l h P=true)
    (x : ℕ) (low : l≤x) (high : x≤h) : P x=true := by
  have v := List.all_eq_true.mp ok (x-l) (List.mem_range.mpr (by omega))
  rwa [Nat.add_sub_of_le low] at v

theorem all_rejected {s : Sums} (data : s=panelA ∨ s=panelB) {a b c d e : ℕ}
    (ab : a<b) (bc : b<c) (cd : c<d) (de : d<e) (top : e≤24) :
    reject s (a-12:ℤ) (b-12:ℤ) (c-12:ℤ) (d-12:ℤ) (e-12:ℤ) = true := by
  have test : after s a=true := by
    have h := tests ⟨a,by omega⟩
    rcases data with rfl|rfl
    · exact h.1
    · exact h.2
  unfold after at test
  have h₁ := specialize test b ab (by omega)
  have h₂ := specialize h₁ c bc (by omega)
  have h₃ := specialize h₂ d cd (by omega)
  exact specialize h₃ e de top

end GridCheck
