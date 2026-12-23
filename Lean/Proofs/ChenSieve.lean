module
public import ChenProducts
public import Mathlib.NumberTheory.SelbergSieve

@[expose] public section


/-! An exact use of Mathlib's Selberg sieve on products minus two.
All support sets are finite. Sign cancellation is preserved in the remainder. -/
namespace Calculator.ChenBridge.Sieve
open Finset ArithmeticFunction BoundingSieve ShiftTest Filter
open Classical PrimeWindows.Benchmark
noncomputable section

/-- One invertible residue class out of φ(d). The value at zero is zero. -/
def density : ArithmeticFunction ℝ := ⟨fun d => (d.totient:ℝ)⁻¹, by simp⟩


structure Moduli (X : ℕ) where
  P : ℕ
  clean : Squarefree P
  size : ∀ p : ℕ, p.Prime → p ∣ P → 2 < p ∧ p ≤ X






structure Box (X : ℕ) where
  B : Finset ℕ
  m : Moduli X
  w : ℕ → ℝ
  valid : IsUpperMoebius w










/-- Signed lower weights are allowed on the shifted prime sequence.
The density term and the remainder are evaluated separately. -/
structure Lower (X : ℕ) where
  divisors : Finset ℕ
  weight : ℕ → ℝ
  valid : ∀ p ∈ band X, Odd p →
    (∑ d ∈ divisors, if d ∣ p+2 then weight d else (0:ℝ)) ≤
      if Nested.keep strict X p then 1 else 0


def lowerMain {X : ℕ} (l : Lower X) :=
  ∑ d ∈ l.divisors, l.weight d * (density d * (primes X).card)






end
end Calculator.ChenBridge.Sieve
