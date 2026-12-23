module
public import FactorTarget
public import FactorRange
public import WindowBarrier
public import PopulationExchange

@[expose] public section


/-!
Use one band for all counts. Every test below is a conditional
implication. The three analytic estimates are explicit premises.
-/
namespace Calculator.Strategy
open ShiftTest Finset ArithmeticFunction
noncomputable section
open Classical

/-- Signed sum of the Liouville function on just the survivors. -/
def signed (X : ℕ) : ℝ :=
  ∑ p ∈ primes X, if passes X p then (-1:ℝ)^cardFactors (p+2) else 0



structure Input (X : ℕ) (M h d n f s w : ℝ) : Prop where
  scale : 0 < M
  lower : h*M ≤ (H X : ℝ)
  triples : (D X : ℝ) ≤ d*M
  close : (nearCount X : ℝ) ≤ n*M
  far : (farCount X : ℝ) ≤ f*(pool X : ℝ)
  odd : signed X ≤ s*(H X : ℝ)
  weight : 27*ShiftTest.sum X ≤ w*M
  fhi : f ≤ 1
  shi : s ≤ 1







open PrimeWindows.Benchmark Filter


end
end Calculator.Strategy
