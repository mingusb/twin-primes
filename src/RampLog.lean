import RampKernel
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A rational lower bound on log p at the left edge of a packet. The estimate is from the positive terms of the atanh expansion with an explicit geometric tail. -/
namespace PrimeWindows.Brun
open Finset

open checks Real

theorem floor_log : (437491167594:ℝ)/10^10 ≤ log Y := by
  have ten : (10:ℝ) = 2*5 := by norm_num
  rw [Y, Nat.cast_pow, Nat.cast_ofNat,log_pow,ten,log_mul (by norm_num) (by norm_num)]
  norm_num
  linarith only [log_two_gt_d9,log_five_gt_d9]

theorem ratio_formula {u v : ℝ} (a : 0 ≤ u) (b : u < v) :
    log ((v+u)/(v-u)) ≤
     2*((3*u*v^2+u^3)*(v^2-u^2)+3*u^5)/(3*v^3*(v^2-u^2)) := by
  have pos : 0 < v := a.trans_lt b
  have d : 0 < v^2-u^2 := by nlinarith only [mul_pos (sub_pos.mpr b) (show 0 < v+u by positivity)]
  have r : u/v < 1 := (div_lt_one pos).mpr b
  have g := log_div_le_sum_range_add (by positivity : 0 ≤ u/v) r 2
  have id : (1+u/v)/(1-u/v) = (v+u)/(v-u) := by
    have : 0 < 1-u/v := sub_pos.mpr r
    have : 0 < v-u := sub_pos.mpr b
    field_simp
  rw [id] at g
  norm_num [sum_range_succ] at g
  have denom : 0 < 1-(u/v)^2 := by
    nlinarith only [r, show 0 ≤ u/v by positivity]
  calc
    _ ≤ 2*(u/v+(u/v)^3/3+(u/v)^5/(1-(u/v)^2)) := by linarith only [g]
    _ = _ := by field_simp

theorem drop {p : ℕ} (hp : 0 < p) (h : p ≤ Y) :
    (0:ℝ) < (bot (Y-p) (Y+p):ℝ) ∧
    (437491167594:ℝ)/10^10 - (top (Y-p) (Y+p):ℝ)/bot (Y-p) (Y+p) ≤ log p := by
  have sl : Y-p < Y+p := by omega
  have g := ratio_formula (Nat.cast_nonneg (α:=ℝ) (Y-p)) (Nat.cast_lt.mpr sl)
  have pos : 0 < (Y+p)^2-(Y-p)^2 := by
    exact Nat.sub_pos_of_lt (Nat.pow_lt_pow_left sl (by decide))
  have bound : (Y-p)^2 ≤ (Y+p)^2 := Nat.pow_le_pow_left sl.le _
  have id : ((↑(Y+p:ℕ):ℝ)+↑(Y-p:ℕ))/(↑(Y+p:ℕ)-↑(Y-p:ℕ)) = (Y:ℝ)/p := by
    rw [Nat.cast_add,Nat.cast_sub h]
    have : (0:ℝ) < p := by positivity
    have : (0:ℝ) < ↑Y + p - (↑Y-p) := by linarith
    field_simp
    ring
  have ypos : (0:ℝ) < Y := by norm_num [Y]
  rw [id,log_div ypos.ne' (by positivity)] at g
  constructor
  · unfold bot
    positivity
  · simp only [top,bot,Nat.cast_add,Nat.cast_mul,Nat.cast_sub bound,Nat.cast_ofNat,Nat.cast_pow] at g ⊢
    linarith only [g,floor_log]

#print axioms drop

end PrimeWindows.Brun
