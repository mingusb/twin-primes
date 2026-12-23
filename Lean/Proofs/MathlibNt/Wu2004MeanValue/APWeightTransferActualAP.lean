module
public import MathlibNt.Wu2004MeanValue.APWeightTransferPayment
public import MathlibNt.Wu2004MeanValue.ActualAP

@[expose] public section


namespace Wu2004MeanValue

open Finset
open scoped BigOperators
open MathlibNt.SieveTheory.Richert1969

noncomputable section

theorem actualAPError_eq_abs_actualAPSum (S : Finset ℕ) (f r : ℕ → ℝ) (d b : ℕ) :
    actualAPError S f r d b = |actualAPSum S f r d b| := by
  classical
  simp only [actualAPError, actualAPSum, sum_filter]




end
end Wu2004MeanValue