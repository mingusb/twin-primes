import QuarticRegion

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

open MathlibNt.SieveTheory.MertensTheorem

variable {U : ℕ} {b : ℝ}

theorem floor_scale (h : 16 ≤ log (Y U)) (c : 1/8 ≤ b) :
    2 ≤ rpowFloor (Y U) b ∧ log (Y U) / 16 ≤ log (rpowFloor (Y U) b) ∧
    b*log (Y U)-1 ≤ log (rpowFloor (Y U) b) ∧ log (rpowFloor (Y U) b) ≤ b*log (Y U) := by
  have g : b*log (Y U) ≥ log (Y U) / 8 := by
    linarith only [mul_le_mul_of_nonneg_right c (yl U).le]
  have p := Chen.yp0 U
  have u : (2:ℝ) ≤ (Y U:ℝ)^b := by
    rw [←Real.log_le_log_iff (by norm_num) (by positivity),Real.log_rpow p]
    linarith only [g,h,Real.log_two_lt_d9]
  have n : 2 ≤ rpowFloor (Y U) b := Nat.le_floor (by simpa using u)
  have np : (0:ℝ) < rpowFloor (Y U) b := by exact_mod_cast (show 0 < rpowFloor (Y U) b by omega)
  have r : (Y U:ℝ)^b ≤ 2 * (rpowFloor (Y U) b:ℝ) := by
    have s : (2:ℝ) ≤ rpowFloor (Y U) b := by exact_mod_cast n
    have k : (Y U:ℝ)^b < (rpowFloor (Y U) b:ℝ)+1 := Nat.lt_floor_add_one _
    linarith only [s,k]
  have l := Real.log_le_log (by positivity) r
  rw [Real.log_rpow p,Real.log_mul (by norm_num) np.ne'] at l
  refine ⟨n,by linarith only [l,g,h,Real.log_two_lt_d9],by linarith only [l,Real.log_two_lt_d9],?_⟩
  rw [← Real.log_rpow p]
  exact Real.log_le_log np (Nat.floor_le (by positivity))

theorem uniform_prefix :
    ∃ B A : ℝ, 0 < A ∧ ∀ U : ℕ, 16 ≤ log (Y U) → ∀ b : ℝ, 1/8 ≤ b →
      |primeReciprocalSum (rpowFloor (Y U) b) - (log (b*log (Y U)) + B)| ≤ A / log (Y U) := by
  obtain ⟨B,C,r⟩ := mertens_second_theorem
  refine ⟨B,16*(|C|+1),by positivity,?_⟩
  intro U h b c
  let n := rpowFloor (Y U) b
  obtain ⟨e,f,g,k⟩ := floor_scale h c
  have p := yl U
  have z : 0 < log n := by unfold n;linarith only [f,p]
  have u : 0 < b*log (Y U) := z.trans_le k
  have j : log (b*log (Y U)) - log (log n) ≤ 1/log n := by
    rw [←Real.log_div u.ne' z.ne']
    refine (log_le_sub_one_of_pos (div_pos u z)).trans ?_
    rw [sub_le_iff_le_add,show 1/log n+1=(1+log n)/log n by rw [add_div,div_self z.ne']]
    exact div_le_div_of_nonneg_right (by unfold n;linarith only [g]) z.le
  have i := Real.log_le_log z k
  have a : C / log n ≤ |C| / log n := div_le_div_of_nonneg_right (le_abs_self C) z.le
  have t : |C| / log n + 1 / log n ≤ 16*(|C|+1)/log (Y U) := by
    rw [←add_div]
    apply (div_le_div_of_nonneg_left (by positivity)
      (by positivity : 0 < log (Y U)/16) f).trans_eq
    ring
  obtain ⟨v,w⟩ := abs_le.mp (r n e)
  exact abs_le.mpr ⟨by linarith only [v,t,j,a],by linarith only [a,w,i,t,one_div_pos.mpr z]⟩

#print axioms floor_scale
#print axioms uniform_prefix
end
end GapTwo.Slide
