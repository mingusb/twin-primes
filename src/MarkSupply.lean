import MarkSquarefree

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

theorem at_wei (h : LargePool 1.2826397587) (b : StripPrice 3372 5000 K) :
    Supply 3372 5000 0.00209061691 := by
  apply excluded_transfer h b
  norm_num [K]
  linarith only [log_loose]

theorem tight (h : LargePool 1.2826397587) (b : StripPrice 673966413 1000000000 K) :
    Supply 673966413 1000000000 0.00000000478 := by
  apply excluded_transfer h b
  norm_num [K]
  linarith only [log_tight]

theorem wei_gain :
    (40:ℝ)*(61483810070100487491/1208925819614629174706176) < 0.00209061691 := by
  norm_num

theorem full_gain :
    (1025631853304867:ℝ)/800000000000000 + 0.000599942 < 1.2826397587 := by
  norm_num

#print axioms at_wei
#print axioms tight
#print axioms wei_gain

end
end PrimeWindows.Benchmark.Marked
