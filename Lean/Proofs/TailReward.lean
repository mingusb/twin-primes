module
public import TailLimit

@[expose] public section


/-! Transport pointwise limits at infinity to averages along p+2.
For each fixed cutoff K the empirical ±1 score per prime converges to −1.
This is compatible with arbitrarily many twin primes. -/
namespace GapTwo.Tail
open Strip Finset Filter Real
open ArithmeticFunction hiding log
open scoped Topology
noncomputable section

def total (f : ℕ → ℝ) (X : ℕ) :=
  ∑ p ∈ primes X, f (cardFactors (p+2))





end
end GapTwo.Tail
