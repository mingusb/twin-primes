module
public import StripTransfer

@[expose] public section


/-! Exact constant comparisons. The main term and the distribution
estimate for discarded products remain visible in the hypotheses. -/
namespace PrimeWindows.Benchmark
open Finset Real Filter
noncomputable section

private theorem log_upper_point {a x : ℝ} (p : 0 < a) (h : 0 ≤ x)
    (b : a < ∑ i ∈ range 10, x^i/(Nat.factorial i:ℝ)) :
    log a < x :=
  (log_lt_iff_lt_exp p).mpr (b.trans_le (Real.sum_le_exp_of_nonneg h _))

set_option maxHeartbeats 1400000 in
theorem ratio34 : log (4/3) < 0.287682073 := by
  apply log_upper_point (by norm_num) (by norm_num)
  norm_num [sum_range_succ,Nat.factorial]



set_option maxHeartbeats 1400000 in
theorem ratio675 : log (40/27) < 0.393042589 := by
  apply log_upper_point (by norm_num) (by norm_num)
  norm_num [sum_range_succ,Nat.factorial]


set_option maxHeartbeats 1400000 in
theorem ratio675a : log (500000/337493) < 0.393063330 := by
  apply log_upper_point (by norm_num) (by norm_num)
  norm_num [sum_range_succ,Nat.factorial]




end
end PrimeWindows.Benchmark
