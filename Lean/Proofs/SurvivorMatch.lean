module
public import Strip.SurvivorWeights
public import ChenTransfer

@[expose] public section


/-! Match the actual support, signed main term and error of the shared
Rosser construction to the calculator. The independent analytic build
proves Strip.Survivor.survivor_bound using the pinned goldbach-lean.
The two remaining estimates concern the density sum and the signed
discrepancy on moduli above X^θ. -/
namespace Calculator.ChenBridge.Survivors
open Finset Filter Classical
open Strip.Survivor
noncomputable section

theorem exact_rows (X : ℕ) : Strip.Survivor.rows X = Nested.rows strict X := rfl


def rosser (X : ℕ) (D : Finset ℕ → ℝ) : Sieve.Lower X where
  divisors := (sets X D).image modulus
  weight := fun d => sign d.primeFactors
  valid := by
    intro p h oddp
    rw [sum_image (Strip.Survivor.unique X D)]
    apply le_trans (le_of_eq ?_) (row (D:=D) (ShiftTest.inside.mp h).2 oddp)
    rw [active,sum_filter]
    apply sum_congr rfl
    intro s m
    rw [factors m]

theorem main (X : ℕ) (D : Finset ℕ → ℝ) :
    Sieve.lowerMain (rosser X D) = Strip.Survivor.density X D * (ShiftTest.primes X).card := by
  unfold Sieve.lowerMain rosser Strip.Survivor.density
  dsimp only
  rw [sum_image (Strip.Survivor.unique X D),sum_mul]
  apply sum_congr rfl
  intro s m
  rw [factors m, mul_assoc]
  exact congrArg (sign s * ·) (product m)





#print axioms exact_rows
end
end Calculator.ChenBridge.Survivors
