module
public import PairLedger

@[expose] public section


/-! Replacing the third intermediate cutoff affects just two terms.
The identity here is pointwise and holds even for repeated prime factors.
The additional repair cost is accounted for separately at the new cutoff. -/
namespace PrimeWindows.PairBand
open PrimeWindows.TwinBins Finset Classical
noncomputable section




def singleAt (r : Cuts) (t : ℝ) (n : ℕ) : ℝ :=
  if ∀ q ∈ n.primeFactors, r.a ≤ q then (TwinBins.count t r.d n:ℝ) else 0



def singles (r : Cuts) (x : ℕ) :=
  ∑ p ∈ starts x, singleAt r ((x:ℝ)^(0.24589:ℝ)) (p+2)



end
end PrimeWindows.PairBand
