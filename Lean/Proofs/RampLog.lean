module
public import RampKernel
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section


/-! A rational lower bound on log p at the left edge of a packet. The estimate is from the positive terms of the atanh expansion with an explicit geometric tail. -/
namespace PrimeWindows.Brun
open Finset

open checks Real

theorem floor_log : (437491167594:ℝ)/10^10 ≤ log Y := by
  have ten : (10:ℝ) = 2*5 := by norm_num
  rw [Y, Nat.cast_pow, Nat.cast_ofNat,log_pow,ten,log_mul (by norm_num) (by norm_num)]
  norm_num
  linarith only [log_two_gt_d9,log_five_gt_d9]




end PrimeWindows.Brun
