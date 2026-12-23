import StripTransfer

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

theorem old_products (h : ChenLi) (d : StripPrice 3 4 3.40017) : SmallPool 0.297732 :=
  feed_strip h d (by linarith only [ratio34])

theorem four_products (h : ChenLi) (d : StripPrice 3 4 3.246034) : SmallPool 0.342074 :=
  feed_strip h d (by linarith only [ratio34])

set_option maxHeartbeats 1400000 in
theorem ratio675 : log (40/27) < 0.393042589 := by
  apply log_upper_point (by norm_num) (by norm_num)
  norm_num [sum_range_succ,Nat.factorial]

theorem narrow_products (h : ChenLi) (d : StripPrice 27 40 3.246034) :
    Supply 27 40 0.0000703 := by
  apply excluded_transfer (m:=1.2759) h d
  push_cast
  linarith only [ratio675]

set_option maxHeartbeats 1400000 in
theorem ratio675a : log (500000/337493) < 0.393063330 := by
  apply log_upper_point (by norm_num) (by norm_num)
  norm_num [sum_range_succ,Nat.factorial]

theorem narrower_products (h : ChenLi) (d : StripPrice 337493 500000 3.246034) :
    Supply 337493 500000 0.000003 := by
  apply excluded_transfer (m:=1.2759) h d
  push_cast
  linarith only [ratio675a]

theorem four_use (top : Pascadi) (h : ChenLi) (d : StripPrice 3 4 3.246034)
    {ε : ℝ} (pos : 0 < ε) (needed : RejectBudget 3.203 0.342074 ε) :
    PaperLib.Nat.TwinPrimeConjecture :=
  solve top (four_products h d) pos needed

theorem larger_credit (x : ℕ) (ε l r : ℝ) :
    credit 3.203 1.2759 0.20052 ε x l r ≤ credit 3.203 1.2759 0.342074 ε x l r :=
  credit_improves (forecast_ge _) (forecast_ge _) le_rfl le_rfl (by norm_num) le_rfl le_rfl

#print axioms four_products
#print axioms narrow_products
#print axioms narrower_products
#print axioms four_use
end
end PrimeWindows.Benchmark
