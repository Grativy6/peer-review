import Panels

/-! Suppose both batches use only the same six bins. Fix the multiplicity
of the bin farthest from the center, subtract its contribution and test
integrality for the other five bins. Index order is 0,-1,1,-2,2,... . -/
namespace GridCheck.Pool

def pos (k : ℕ) : ℕ := if k<12 then 2*(12-k)-1 else 2*(k-12)
def val (i : ℕ) : ℤ := if i%2=0 then (i:ℤ)/2 else -((i:ℤ)+1)/2

theorem inverse {k : ℕ} (le : k≤24) : pos k ≤ 24 ∧ val (pos k)=(k:ℤ)-12 := by
  unfold val pos
  split_ifs <;> omega

def mirror : Sums := ⟨5,1055,-67,16127⟩

def permit (s : Sums) (j : ℕ) (f a b c d e : ℤ) :=
  let h := poly b c d e a
  let r := total s b c d e - j * poly b c d e f
  r%h == 0 && decide (0 ≤ r*h)

def test (s : Sums) (a b c d e f : ℤ) :=
  (List.range (19848/f.natAbs^4)).any fun i =>
    let chk := permit s (i+1) f
    chk e a b c d && chk d a b c e && chk c a b d e &&
    chk b a c d e && chk a b c d e

def reject (a b c d e f : ℕ) :=
  !(test panelA (val a) (val b) (val c) (val d) (val e) (val f) &&
    test mirror (val a) (val b) (val c) (val d) (val e) (val f))

def block (i : ℕ) :=
  let f := i+5
  (List.range f).all fun e =>
    (List.range e).all fun d =>
      (List.range d).all fun c =>
        (List.range c).all fun b =>
          (List.range b).all fun a =>
            reject a b c d e f

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem tests (i : Fin 20) : block i.val=true := by
  fin_cases i <;> as_aux_lemma => decide +kernel

theorem exclude {a b c d e f : ℕ} (ab : a<b) (bc : b<c) (cd : c<d)
    (de : d<e) (ef : e<f) (cap : f≤24) : reject a b c d e f=true := by
  have h : block (f-5)=true := tests ⟨f-5,by omega⟩
  simp only [block,show f-5+5=f by omega,List.all_eq_true,List.mem_range] at h
  exact h e ef d de c cd b bc a ab

end GridCheck.Pool
