module
public import SiftWorksheet

@[expose] public section


namespace GapTwo.Mirror
open Strip Strip.Survivor Finset Filter Real Classical
open ArithmeticFunction hiding log
open scoped Topology
noncomputable section

/-- At any cut, the short sum minus the long sum is the same.
No squarefreeness condition is imposed on the neighbor. -/
def short (D k n : ℕ) :=
  ∑ d ∈ n.divisors, if k*d ≤ D then
    (moebius d : ℝ) * (log D - log k - log d) else 0

def long (D k n : ℕ) :=
  ∑ d ∈ n.divisors, if D < k*d then
    (moebius d : ℝ) * (log k + log d - log D) else 0

theorem zero_mass {n : ℕ} (hn : 1 < n) :
    ∑ d ∈ n.divisors, (moebius d : ℝ) = 0 := by
  rw [←Int.cast_sum, ← coe_mul_zeta_apply, moebius_mul_coe_zeta,
    ArithmeticFunction.one_apply, if_neg hn.ne', Int.cast_zero]

theorem at_cut (D k : ℕ) {n : ℕ} (hn : 1 < n) :
    short D k n - long D k n = vonMangoldt n := by
  have h := sum_moebius_mul_log_eq (n := n)
  simp only [ArithmeticFunction.log_apply] at h
  rw [short, long, ←sum_sub_distrib]
  calc
    _ = ∑ d ∈ n.divisors, ((moebius d : ℝ) * (log D - log k) -
        (moebius d : ℝ) * log d) := by
      apply sum_congr rfl
      intro d _
      rcases le_or_gt (k*d) D with i|i
      · rw [if_pos i, if_neg (not_lt.mpr i)];ring
      · rw [if_neg (not_le.mpr i), if_pos i];ring
    _ = _ := by rw [sum_sub_distrib, ←sum_mul, zero_mass hn, zero_mul,h]; ring


end
end GapTwo.Mirror
