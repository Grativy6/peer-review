import Mixes

/-! Control experiment. Two unequal known input mixtures and the output
alone recover balanced risk even without the three-flag checks. The
checks let us use a counter with twice the separation in expected rate. -/
noncomputable section
namespace Voter.Bench

def score (f w : Table) := total fun x y z q => f x y z q * w x y z q
def ones : Table := fun _ _ _ q => if q then 1 else 0

theorem output {s t : Table} (ht : Law t) (b : ℝ) :
    score ones (mix b s t) = (1-b)*risk s + b*(1-risk t) := by
  conv_rhs => rhs; rhs; lhs; rw [← ht.2]
  norm_num [score,ones,total,mix,readout,vote,risk,wrong]
  ring

theorem simple_one (w : Table) (h : Law w) (b : ℝ) :
    score ones (readout b w) = b+(1-2*b)*risk w := by
  rw [← agrees,output h];ring

theorem simple_two {s t : Table} (ht : Law t) (b c : ℝ) :
    score ones (mix b s t) - score ones (mix c s t) =
      (c-b)*(2*target s t-1) := by
  rw [output ht,output ht,target];ring

theorem plain_repair {s t : Table} (ht : Law t) :
    target s t = 1/2 + score ones (mix (1/4) s t) - score ones (mix (3/4) s t) := by
  linarith [simple_two (s:=s) ht (1/4) (3/4)]

theorem both_costs {s t : Table} (hs : Eligible s) (ht : Eligible t) (b : ℝ) :
    light (mix b s t) = 2*score ones (mix b s t) + (1-18*b)/16 := by
  rw [output ht.1]
  obtain ⟨x,_,_,rfl⟩ := complete hs
  obtain ⟨y,_,_,rfl⟩ := complete ht
  rw [level,losses,losses]
  ring

theorem output_contrast : contrast ones = 4 := by
  norm_num [ones,contrast,eight,divided]

theorem mixed_score (f : Table) (b : ℝ) (s t : Table) :
    score f (mix b s t) = (1-b)*rate f 0 s + b*rate f 1 t := by
  simp only [score,total,mix,rate];ring

theorem combined {s t u v : Table} (h : Same s u) (j : Same t v) (f : Table) (b : ℝ) :
    score f (mix b s t) - score f (mix b u v) =
      contrast f * ((1-b)*(s true true true true - u true true true true) -
        b*(t true true true true - v true true true true)) := by
  rw [mixed_score,mixed_score]
  conv_lhs => lhs; rw [h.classify,j.classify,change_rate,change_rate f v]
  ring

theorem strongest {s t u v : Table} (h : Same s u) (j : Same t v)
    {f : Table} (hf : Bounded f) (b : ℝ) :
    |score f (mix b s t) - score f (mix b u v)| ≤
      |light (mix b s t) - light (mix b u v)| := by
  change _ ≤ |score counter _ - score counter _|
  rw [combined h j,combined h j counter,counter_contrast,abs_mul,abs_mul (8:ℝ),
    abs_of_pos (by norm_num : (0:ℝ) < 8)]
  exact mul_le_mul_of_nonneg_right (unique_counter hf).1 (abs_nonneg _)

#print axioms output
#print axioms simple_one
#print axioms simple_two
#print axioms plain_repair
#print axioms both_costs
#print axioms output_contrast
#print axioms combined
#print axioms strongest
end Voter.Bench
