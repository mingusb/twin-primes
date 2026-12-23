module
public import MarkSquarefree

@[expose] public section


/-! Consequences at two further cutoffs. Each application requires
the strip estimate for that same exponent. -/
namespace PrimeWindows.Benchmark.Marked
open SieveDigits PrimeWindows.Triple Real MeasureTheory Filter
open scoped Topology
noncomputable section

set_option maxHeartbeats 1800000 in
theorem log_loose : log (5000/3372) < 0.393931872295 := by
  rw [log_lt_iff_lt_exp (by norm_num)]
  apply lt_of_lt_of_le _ (Real.sum_le_exp_of_nonneg (by norm_num) 15)
  norm_num [Finset.sum_range_succ,Nat.factorial]

set_option maxHeartbeats 1800000 in
theorem log_tight : log (1000000000/673966413) < 0.394575001656 := by
  rw [log_lt_iff_lt_exp (by norm_num)]
  apply lt_of_lt_of_le _ (Real.sum_le_exp_of_nonneg (by norm_num) 15)
  norm_num [Finset.sum_range_succ,Nat.factorial]






end
end PrimeWindows.Benchmark.Marked
