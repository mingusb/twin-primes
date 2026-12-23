import ChenDecay

/-! Relate the exact natural-number divisions in ChenGrid.reduction to
the corresponding inequalities on the real line. -/
namespace Calculator.ChenBridge.Decode
open Calculator.ChenGrid Decay Products
noncomputable section

def point (n : ℕ) : ℝ := (n:ℝ) / unit
def credit (n : ℕ) : ℝ := (n:ℝ) / scale

theorem up : (0:ℝ) < unit := by norm_num [unit]
theorem sp : (0:ℝ) < scale := by norm_num [scale]

theorem mono : Monotone point :=
  fun _ _ h => div_le_div_of_nonneg_right (Nat.cast_le.mpr h) up.le

theorem zero (n : ℕ) : 0 ≤ point n :=
  div_nonneg (Nat.cast_nonneg _) up.le

theorem plus (i j : ℕ) : point (i+j) = point i + point j := by
  simp only [point,Nat.cast_add,add_div]

theorem clamp (i j : ℕ) : point (i-j) = max (point i - point j) 0 := by
  rcases le_total i j with a|a
  · rw [Nat.sub_eq_zero_of_le a,max_eq_right (sub_nonpos.mpr (mono a))]
    simp [point]
  rw [max_eq_left (sub_nonneg.mpr (mono a))]
  simp only [point,Nat.cast_sub a,sub_div]

theorem cplus (i j : ℕ) : credit (i+j) = credit i + credit j := by
  simp only [credit,Nat.cast_add,add_div]

theorem reciprocal {s r : ℕ} (hs : 0 < s) (hr : 0 < r) :
    credit (2*unit*scale*(r-s)/(r*s)) ≤
       2 * max (point r - point s) 0 / (point r * point s) := by
  rw [←clamp]
  unfold credit
  refine (div_le_div_of_nonneg_right
    (lower_round _ _ (Nat.mul_pos hr hs)) sp.le).trans_eq ?_
  simp only [Nat.cast_mul,Nat.cast_ofNat,point]
  have a := up.ne'
  have b := sp.ne'
  field_simp

theorem one_eighth (n : ℕ) :
    credit (n * (scale/(8*unit))) = point n / 8 := by
  norm_num [credit,point,scale,unit]
  ring

theorem one_sixteenth (n : ℕ) :
    credit (n * (scale/(16*unit))) = point n / 16 := by
  norm_num [credit,point,scale,unit]
  ring

theorem grid_lower {s : ℕ} (pos : 0 < s) (h : ℕ) :
    credit (reduction s h) ≤ Decay.gain (point s) (point h) := by
  have m3 : point (3*unit) = 3 := by norm_num [point,unit]
  have m4 : point (13*unit/4) = 13/4 := by norm_num [point,unit]
  have m7 : point (7*unit/2) = 7/2 := by norm_num [point,unit]
  have m := reciprocal pos (show 0 < min (s+h) (3*unit) by
    have v : 0 < unit := by decide
    exact lt_min (by omega) (by positivity))
  unfold reduction
  rw [cplus,cplus,one_eighth,one_sixteenth]
  simp only [clamp,mono.map_min,mono.map_max,plus,m3,m4,m7] at m ⊢
  exact add_le_add_left (add_le_add_left m _) _

theorem certified {F : ℝ → ℝ} (rule : Law F) {s h : ℕ} {x d : ℝ}
    (x1 : 1 ≤ x) (xs : x ≤ point s) (hd : point h ≤ d) :
    credit (reduction s h) ≤ F x-F (x+d) := by
  have p : 0 < s := by
    by_contra! bad
    rw [Nat.eq_zero_of_le_zero bad] at xs
    simp [point] at xs
    linarith
  exact (grid_lower p h).trans (lower_gain rule x1 xs (zero h) hd)

#print axioms grid_lower
#print axioms certified
end
end Calculator.ChenBridge.Decode
