module
public import Strip.Spec
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section


/-! Prime counts for the positive shift, with the same strict endpoint,
center and normalization as the calculator. -/
namespace Strip.Survivor
open Finset Real Filter Classical
noncomputable section

def keep (X p : ℕ) := (2*X+2)^3 < (p+2).minFac^11
def rows (X : ℕ) := (primes X).filter (keep X)
def classSize (X d : ℕ) := ∑ p ∈ primes X, if d ∣ p+2 then (1:ℝ) else 0
def mean (X d : ℕ) := (d.totient:ℝ)⁻¹ * (primes X).card
def remainder (X d : ℕ) := classSize X d - mean X d

def low (X : ℕ) (θ : ℝ) :=
  (Icc 1 X).filter fun (d : ℕ) => Odd d ∧ (d:ℝ) ≤ (X:ℝ)^θ

def smallError (X : ℕ) (θ : ℝ) := ∑ d ∈ low X θ, |remainder X d|

end
end Strip.Survivor
