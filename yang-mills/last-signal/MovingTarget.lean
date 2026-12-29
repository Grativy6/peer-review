import NoEscape
/-!
Each cutoff runs its own tournament, with its own errors and winners.
One fixed label at ONE fixed horizon transfers the obstruction across
the limit. From then on every late winner loses on that cutoff.
-/
open Filter
open scoped Topology
noncomputable section
namespace LastSignal

variable {I : Type*} {l : Filter I} {f : ℕ → ℕ → ℝ} {u : I → ℕ → ℕ → ℝ}
    {ask : ℕ → ℕ} {keep : I → ℕ → ℕ} {K q : ℝ} {e noise : ℕ → ℝ}
    (h : ∀ j, Shape (f j)) (hs : ∀ i j, Shape (u i j))
    (conv : ∀ j n, Tendsto (fun i => u i j n) l (𝓝 (f j n)))
    (fair : Fair ask) (grid : ∀ i, Screen (u i) ask (keep i) K e)

/-- Arbitrarily late rounds on cofinal sites. The round may depend on the site. -/
def Cofinal (l : Filter I) (P : I → ℕ → Prop) :=
  ∀ N, ∃ᶠ i in l, ∃ n ≥ N, P i n

include h hs conv fair grid in
theorem uniform_failure (hq : 0 < q) (fine : Small e q) (tiny : Small noise q)
    (bad : ¬ ∀ j, Caps (f j) q) :
    ∃ N, ∀ᶠ i in l, ∀ n ≥ N, ¬ Pass (u i) (keep i) q noise n := by
  push Not at bad
  obtain ⟨j,no⟩ := bad
  obtain ⟨t,c,qt,hc,high⟩ := exposed (h j) hq no
  obtain ⟨p,qp,pt⟩ := exists_between qt
  obtain ⟨r,qr,rp⟩ := exists_between qp
  have hr := hq.trans qr
  have hp := hq.trans qp
  have d := sub_pos.mpr rp
  let A := r/(p-r)
  have ha : 0 < A := div_pos hr d
  have start := geometric hp pt (a:=K*(1+A)+1) hc
  have debt := geometric hr rp (a:=1) (sub_pos.mpr qp)
  obtain ⟨b,hb⟩ := eventually_atTop.1
    ((fine r qr).and ((tiny r qr).and (debt.and (high.and start))))
  obtain ⟨k,bk,yes⟩ := frequently_atTop.1 (fair j) b
  let M := k+1
  have bm : b ≤ M := by unfold M;omega
  have big := (hb M bm).2.2.2.2.trans_le (hb M bm).2.2.2.1
  refine ⟨M,?_⟩
  filter_upwards [(conv j M).eventually (lt_mem_nhds big)] with i greater
  have ka := zero_lt_one.trans_le (grid i).factor
  have z := (grid i).tryNew k
  rw [yes] at z
  change u i j M ≤ K*u i (keep i M) M+e M at z
  have claim : p^M + A*r^M < u i (keep i M) M := by
    have le := pow_le_pow_left₀ hr.le rp.le M
    apply lt_of_mul_lt_mul_left _ ka.le
    linarith only [z,(hb M bm).1,greater,le,mul_le_mul_of_nonneg_left le (mul_pos ka ha).le]
  have active := persists (hs i) (grid i) hr rp ha.le (mul_div_cancel₀ _ d.ne').symm.le
    (fun n mn => (hb n (bm.trans mn)).1) claim
  intro n hn
  have upper := (le_add_of_nonneg_right (mul_nonneg ha.le (pow_pos hr n).le)).trans_lt (active n hn)
  have a := sustain (hs i _) hp _ upper
  have s := hb n (bm.trans hn)
  unfold Pass
  linarith only [a,s.2.1,s.2.2.1,mul_lt_mul_of_pos_left upper (sub_pos.mpr qp)]

include h hs conv fair grid in
theorem diagonal (hq : 0 < q) (fine : Small e q) (tiny : Small noise q)
    (hits : Cofinal l (fun i n => Pass (u i) (keep i) q noise n)) :
    ∀ j, Caps (f j) q := by
  by_contra bad
  obtain ⟨N,stop⟩ := uniform_failure h hs conv fair grid hq fine tiny bad
  obtain ⟨i,⟨n,hn,pass⟩,loss⟩ := ((hits N).and_eventually stop).exists
  exact loss n hn pass

#print axioms uniform_failure
#print axioms diagonal
end LastSignal

