import SharpReading
/-!
Every label returns 1/2 and 1/4 on its first two normalized
readings. A hidden tail can change the common cap without
changing either reading anywhere or any fixed initial replay.
-/
open Filter
open scoped Topology
noncomputable section
namespace LastSignal

def duet (r : ℝ) (n : ℕ) := (r^n + (1-r)^n)/4

theorem duet_shape {r : ℝ} (l : 1/2 ≤ r) (h : r < 1) : Shape (duet r) := by
  have p : 0 < r := by linarith
  have b := sub_pos.mpr h
  refine ⟨by norm_num [duet],fun _ => by unfold duet; positivity,?_,?_⟩
  · apply antitone_nat_of_succ_le
    intro n
    unfold duet
    rw [pow_succ,pow_succ]
    linarith only [mul_nonneg (pow_pos p n).le b.le,mul_nonneg (pow_pos b n).le p.le]
  · intro n
    have eq : duet r n * duet r (n+2) - duet r (n+1)^2 =
        r^n*(1-r)^n*(2*r-1)^2/16 := by
      unfold duet
      rw [pow_add,pow_add,pow_succ,pow_succ]
      ring
    exact sub_nonneg.mp (eq.symm ▸ (show 0 ≤ r^n*(1-r)^n*(2*r-1)^2/16 by positivity))

theorem duet_cap {r : ℝ} (l : 1/2 ≤ r) (h : r < 1) : Caps (duet r) r := by
  intro n
  unfold duet
  rw [pow_succ,pow_succ]
  linarith only [mul_nonneg (pow_pos (sub_pos.mpr h) n).le (show 0 ≤ 2*r-1 by linarith)]

theorem sharp_duet {r b : ℝ} (l : 1/2 ≤ r) (h : r < 1) (p : 0 < b)
    (cap : Caps (duet r) b) : r ≤ b := by
  by_contra! no
  obtain ⟨n,gt⟩ := (geometric p no (a:=4) zero_lt_one).exists
  have up := back (duet_shape l h) p n (cap n)
  unfold duet at up
  linarith only [up,gt,pow_pos (sub_pos.mpr h) n]

def closedHall (_ : ℕ) := duet (3/4)
def mode (d i : ℕ) := if i < 2*d then (3:ℝ)/4 else 1-1/((↑(i/2 : ℕ):ℝ)+5)
def openHall (d i : ℕ) := duet (mode d i)

theorem modes (d i : ℕ) : 1/2 ≤ mode d i ∧ mode d i < 1 := by
  unfold mode
  split
  · norm_num
  constructor
  · have g : 1/((↑(i/2 : ℕ):ℝ)+5) ≤ 1/2 :=
      one_div_le_one_div_of_le (by norm_num) (by linarith [Nat.cast_nonneg (α:=ℝ) (i/2)])
    linarith
  · exact sub_lt_self _ (by positivity)

theorem closed_shape (i : ℕ) : Shape (closedHall i) := duet_shape (by norm_num) (by norm_num)
theorem open_shape (d i : ℕ) : Shape (openHall d i) :=
  duet_shape (modes d i).1 (modes d i).2

theorem closing : edge closedHall = 3/4 := by
  have c : 0 < edge closedHall := lt_of_lt_of_le
    (show 0 < ratio closedHall 0 0 by norm_num [ratio,closedHall,duet]) (below closed_shape _ _)
  exact le_antisymm ((edge_iff closed_shape (by norm_num : (0:ℝ) ≤ 3/4)).mpr
    fun _ => duet_cap (by norm_num) (by norm_num))
    (sharp_duet (by norm_num) (by norm_num) c ((edge_iff closed_shape c.le).mp le_rfl 0))

theorem opening (d : ℕ) : edge (openHall d) = 1 := by
  have c : 0 < edge (openHall d) := lt_of_lt_of_le
    (show 0 < ratio (openHall d) 0 0 by norm_num [ratio,openHall,duet])
      (below (open_shape d) _ _)
  refine le_antisymm (ceiling (open_shape d)) ?_
  by_contra! no
  obtain ⟨m,hm⟩ := exists_nat_gt (1/(1-edge (openHall d)))
  let i := 2*(m+d)
  have b := sharp_duet (modes d i).1 (modes d i).2 c
    ((edge_iff (open_shape d) c.le).mp le_rfl i)
  rw [mode,ite_eq_right (by unfold i; omega : ¬ i < 2*d),show i/2=m+d by unfold i;omega] at b
  have high := (div_lt_iff₀ (sub_pos.mpr no)).mp hm
  have up := (le_div_iff₀ (by positivity : (0:ℝ) < ↑(m+d)+5)).mp
    (show 1-edge (openHall d) ≤ 1/((↑(m+d):ℝ)+5) by linarith only [b])
  push_cast at up
  linarith only [high,up,mul_pos (sub_pos.mpr no) (show 0 < (d:ℝ)+5 by positivity)]

theorem first_two (d i : ℕ) :
    openHall d i 0 = closedHall i 0 ∧ openHall d i 1 = closedHall i 1 := by
  unfold openHall closedHall duet
  constructor <;> ring

theorem hidden (d n : ℕ) (l : n < 2*d*(2*d)+2*d) :
    openHall d (circuit n) = closedHall (circuit n) := by
  have lt : circuit n < 2*d := by
    by_contra! ge
    let u := circuit n
    have le : 2*d*(2*d) ≤ u*u := Nat.mul_le_mul ge ge
    have t : Nat.pair u (Nat.unpair n).2 = n := Nat.pair_unpair n
    unfold Nat.pair at t
    split at t
    · next h =>
      have b := Nat.mul_le_mul (le_of_lt h) (le_of_lt h)
      change 2*d ≤ u at ge
      omega
    · change 2*d ≤ u at ge
      omega
  simp only [openHall,mode,ite_eq_left lt,closedHall]

theorem same_run (d n : ℕ) (hd : 0 < d) (l : n ≤ 2*d*(2*d)+2*d) :
    choose circuit (openHall d) 1 n = 0 ∧ choose circuit closedHall 1 n = 0 := by
  induction n with
  | zero => exact ⟨rfl,rfl⟩
  | succ n ih =>
    have b := ih (by omega)
    have z : openHall d 0 = closedHall 0 := by
      simp [openHall,mode,closedHall,hd]
    rw [choose.eq_2,choose.eq_2,b.1,b.2,hidden d n l,z]
    simp [closedHall]

theorem finite_agreement (N : ℕ) :
    ∃ d, (∀ i, openHall d i 0 = closedHall i 0 ∧ openHall d i 1 = closedHall i 1) ∧
      (∀ n ≤ N, choose circuit (openHall d) 1 n = choose circuit closedHall 1 n ∧
        openHall d (circuit n) = closedHall (circuit n)) ∧
      edge closedHall = 3/4 ∧ edge (openHall d) = 1 := by
  refine ⟨N+1,first_two _,?_,closing,opening _⟩
  intro n hn
  have lt : n < 2*(N+1)*(2*(N+1))+2*(N+1) := by omega
  have v := same_run _ _ (by omega) lt.le
  exact ⟨v.1.trans v.2.symm,hidden _ _ lt⟩

#print axioms duet_shape
#print axioms duet_cap
#print axioms sharp_duet
#print axioms modes
#print axioms closed_shape
#print axioms open_shape
#print axioms closing
#print axioms opening
#print axioms first_two
#print axioms hidden
#print axioms same_run
#print axioms finite_agreement
end LastSignal

