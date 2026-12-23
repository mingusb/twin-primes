module
public import MathlibNt.Wu2004MeanValue.LowSource

@[expose] public section


/-! Actual real prime endpoints in the low primitive conductor source.
The scale `x` is natural; endpoints and the fixed product constant are real. -/

namespace Wu2004MeanValue
open Classical Finset
open AnalyticNumberTheory.LargeSieve
open AnalyticNumberTheory.LargeSieve.PanLow
open scoped BigOperators
noncomputable section

def lowPrimeSet (r : ℝ) (h : ℕ) : Finset ℕ :=
  (range (⌊r⌋₊ + 1)).filter (fun p => p.Prime ∧ p.Coprime h)


def lowRealMovingSource (f : ℕ → ℂ)
    (r : (q : ℕ) → PrimitiveCharacter q → ℕ → ℝ) (S : Finset ℕ) (h Q : ℕ) : ℝ :=
  ∑ q ∈ Icc 2 Q, (q.totient : ℝ)⁻¹ * ∑ χ : PrimitiveCharacter q,
    ‖∑ a ∈ S, f a * χ.1 (a : ZMod q) *
      ∑ p ∈ lowPrimeSet (r q χ a) h, χ.1 (p : ZMod q)‖

theorem lowRealMovingSource_eq_natural (f : ℕ → ℂ)
    (r : (q : ℕ) → PrimitiveCharacter q → ℕ → ℝ) (S : Finset ℕ) (h Q : ℕ) :
    lowRealMovingSource f r S h Q =
      lowMovingSource f (fun q χ a => ⌊r q χ a⌋₊) S h Q := by
  simp only [lowRealMovingSource, lowMovingSource, lowPrimeSet,
    sum_filter, coprimePrimePrefix]


end
end Wu2004MeanValue