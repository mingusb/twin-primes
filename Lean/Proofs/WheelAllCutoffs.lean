module
public import WheelFinite

@[expose] public section


namespace PrimeWindows.Brun.Pole.Gu
open Real Set MeasureTheory Finset Filter Topology
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 4600

namespace Wheel

theorem step_decay (x y : ℝ) (lo : 400 ≤ x) (up : 0 < y)
    (h : y^2 = x^2+1) :
    (1 + 2*(1/(x^2*(x^2-2)))*(x+1))*(1+5/y) ≤ 1+5/x := by
  have nx : 0 < x := by linarith
  have nx' : 0 < x^2-2 := by nlinarith
  have hxy : y ≤ x+1 := by nlinarith
  have e : 1+5/x = 1+5/y+5/(x*y*(x+y)) := by
    field_simp
    nlinarith
  rw [e,add_mul,one_mul]
  refine add_le_add le_rfl ?_
  field_simp
  have bound : 2*(x+1)*(y+5)*(x+y) ≤ 2*(x+1)*(x+1+5)*(x+(x+1)) := by gcongr
  have large : 0 ≤ (x-400)*x^2 := mul_nonneg (by linarith) (sq_nonneg _)
  nlinarith

def reserve (n : ℕ) := P n * (1+5/√n)

theorem decay (n : ℕ) (h : 160008 ≤ n) : reserve (n+1) ≤ reserve n := by
  have r : 160008 ≤ (n:ℝ) := by exact_mod_cast h
  have l : 400 ≤ √(n:ℝ) := by
    rw [Real.le_sqrt (by norm_num) (by positivity)]
    linarith
  have low : 0 < (n:ℝ) := by linarith
  have succ : 0 < ((n+1:ℕ):ℝ) := by positivity
  unfold reserve
  by_cases h' : good n
  · rw [PS h',mul_assoc]
    have g := step_decay _ _ l (Real.sqrt_pos.mpr succ)
      (by rw [Real.sq_sqrt succ.le,Real.sq_sqrt low.le,Nat.cast_add,Nat.cast_one])
    rw [Real.sq_sqrt low.le] at g
    exact mul_le_mul_of_nonneg_left g (P0 _).le
  rw [PS' h']
  have hn : (n:ℝ) ≤ ((n+1:ℕ):ℝ) := by push_cast; linarith
  have hpos := P0 n
  gcongr

theorem at_most (m : ℕ) : P m ≤ 1.538 := by
  by_cases h : 160008 ≤ m
  · have l : 400 ≤ √(160008:ℝ) := by
      rw [Real.le_sqrt (by norm_num) (by norm_num)]
      norm_num
    have r : reserve m ≤ reserve 160008 := by
      induction m, h using Nat.le_induction with
      | base => exact le_rfl
      | succ n hn ih => exact (decay n hn).trans ih
    refine (le_mul_of_one_le_right (P0 m).le (show 1 ≤ 1+5/√(m:ℝ) from
      le_add_of_nonneg_right (by positivity))).trans (r.trans ?_)
    unfold reserve
    rw [Nat.cast_ofNat]
    refine (mul_le_mul first_part (add_le_add le_rfl (div_le_div_of_nonneg_left
      (by norm_num : (0:ℝ) ≤ 5) (by norm_num) l)) (by positivity) (by norm_num)).trans ?_
    norm_num
  have rise : Monotone P := monotone_nat_of_le_succ fun i => by
    by_cases hi : good i
    · rw [PS hi]
      have b := cp hi
      exact le_mul_of_one_le_right (P0 i).le (le_add_of_nonneg_right (by positivity))
    rw [PS' hi]
  exact (rise (le_of_not_ge h)).trans (first_part.trans (by norm_num))



end Wheel

end
end PrimeWindows.Brun.Pole.Gu
