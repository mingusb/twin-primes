module
public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

@[expose] public section


/-! Statement shared between the calculator and the distribution proof.
All the definitions below mirror ShiftTest and PrimeWindows.Benchmark. -/
namespace Strip
open Finset ArithmeticFunction Real Filter Classical
noncomputable section

def clean (X n : ℕ) : Prop := ∀ q : ℕ, q.Prime → q ∣ n → 2*X+2 < q^4
def primes (X : ℕ) := (Ioc X (2*X)).filter Nat.Prime
def semiRows (X : ℕ) :=
  (primes X).filter fun p => clean X (p+2) ∧ cardFactors (p+2) = 2
def closeFactors (n : ℕ) : Prop := n ^ 99 ≤ n.minFac ^ 200
def rows (X : ℕ) := (semiRows X).filter fun p => closeFactors (p+2)

def c₂ : ℝ := ∏' p : ℕ, if p.Prime ∧ 2 < p then 1 - 1 / ((p:ℝ)-1)^2 else (1:ℝ)
def forecast (X : ℕ) := 2 * c₂ * (X:ℝ) / (log (X:ℝ))^2

def Claim : Prop := ∀ ε : ℝ, 0 < ε → ∀ᶠ X : ℕ in atTop,
    ((rows X).card:ℝ) ≤ (4*Real.log (101/99)+ε)*forecast X

end
end Strip
