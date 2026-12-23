module
public import SlideUnit

@[expose] public section


namespace GapTwo.Slide
open Strip Strip.Survivor Finset Filter Real Classical
open ArithmeticFunction hiding log
open scoped Topology
open Strip.Survivor.Ordinary
open Strip.Triple (Y yp yl y_top)
open Wu2004MeanValue MathlibNt.SieveTheory.LinearSieve
open GapTwo.Screen
open GapTwo.Linear (rad baseSet kept)
open Strip.Triple (atLog)
open GapTwo.Quartic
noncomputable section

variable {X : ℕ} {a : ℝ}

theorem slack (p : 0 < a) (h : a ≤ 1) (x : 6000000 ≤ a*log (Y X)) :
    ((3+a)/(4+a))*log (Y X) ≤ endpoint a * ((8/(4+a))*log (Y X)-1) := by
  obtain ⟨_,t,v⟩ := room p h
  have g := mul_le_mul_of_nonneg_right v (yl X).le
  have c : endpoint a * (4+a) ≤ 5 :=
    (mul_le_of_le_one_left (by linarith) t).trans (by linarith)
  field_simp
  linarith only [g,c,x]

theorem fit (p : 0 < a) (h : a ≤ 1) (x : 6000000 ≤ a*log (Y X)) :
    ∃ U : ℕ, log (Y X) ≤ log (Y U) ∧ edge U 8 ≤ rad X (4+a) ∧
      (Y X:ℝ)^((3+a)/(4+a)) ≤ (Y U:ℝ)^(endpoint a) := by
  let L := (Y X:ℝ)^(8/(4+a))
  let U := ⌊L/4⌋₊
  have g := Chen.yp0 X
  have lp : 0 < L := by unfold L;positivity
  have lx : 6000000 ≤ log (Y X) := x.trans (mul_le_of_le_one_left (yl X).le h)
  have l : 4 ≤ L := by
    rw [←Real.log_le_log_iff (by norm_num) lp]
    have u : (1:ℝ) ≤ 8/(4+a) := by rw [le_div_iff₀ (by linarith)];linarith
    unfold L
    rw [Real.log_rpow g]
    linarith only [mul_le_mul_of_nonneg_right u (yl X).le,lx,log_le_sub_one_of_pos
      (by norm_num : (0:ℝ)<4)]
  have w : (Y U:ℝ) ≤ L ∧ L ≤ 2*(Y U:ℝ) := by
    have lo : (U:ℝ) ≤ L/4 := Nat.floor_le (by positivity)
    have hi : L/4 < (U:ℝ)+1 := Nat.lt_floor_add_one _
    unfold Y
    push_cast
    constructor <;> linarith only [l,lo,hi]
  have f : 8/(4+a)*log (Y X)-1 ≤ log (Y U) := by
    have q := Real.log_le_log lp w.2
    unfold L at q
    rw [Real.log_rpow g,Real.log_mul (by norm_num) (Chen.yp0 U).ne'] at q
    linarith only [q,Real.log_two_lt_d9]
  refine ⟨U,?_,?_,?_⟩
  · have u : (3:ℝ)/2 ≤ 8/(4+a) := by rw [le_div_iff₀ (by linarith)];linarith
    linarith only [f,lx,mul_le_mul_of_nonneg_right u (yl X).le]
  · refine (Real.rpow_le_rpow (Chen.yp0 U).le w.1 (by positivity : (0:ℝ) ≤ 1/(8:ℕ))).trans_eq ?_
    unfold L
    rw [←Real.rpow_mul g.le,rad,Chen.edge]
    norm_num
  have up := Chen.yp0 U
  rw [←Real.log_le_log_iff (by positivity) (by positivity),Real.log_rpow g,Real.log_rpow (Chen.yp0 U)]
  exact (slack p h x).trans (mul_le_mul_of_nonneg_left f (room p h).1.le)



end
end GapTwo.Slide
