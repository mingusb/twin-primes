module
public import ChenGrid
public import ChenBridge
public import QuarterCosts

@[expose] public section


/-! Compare the number of close products to a Chen count in one interval.
The three distribution inputs remain explicit. No sieve bound is an axiom. -/
namespace Calculator.ChenBridge
open ShiftTest PrimeWindows.Benchmark Finset ArithmeticFunction Filter
open Aggregate.Price Classical
noncomputable section

def strict : Nested.Cut := ⟨3,11,by decide,by decide,by decide⟩


/-- Uniform lower sums for the two corrections (4.14) and (5.4) in
Ratliff, doi:10.5281/zenodo.24441524. The analytic passage from these
sums to the positive shift is the first hypothesis in Inputs. -/
def gridGain : ℝ :=
  ((ChenGrid.initialSum 896 + ChenGrid.quotientSum 896 : ℕ) : ℝ) / ChenGrid.scale


def survivorPrice : ℝ := (7/2)*Real.log 3 - 4*Real.log 2 -
    2*Real.log (9/7) + gridGain


def triplePrice : ℚ := bill (tiles (3/11))


/-- All counts refer to (X,2X]. The price of close products here is
an interval estimate, not the difference of two cumulative upper bounds. -/
structure Inputs : Prop where
  survivors : ∀ ε : ℝ, 0 < ε → ∀ᶠ X : ℕ in atTop,
    (survivorPrice-ε)*forecast X ≤ (Nested.rows strict X).card
  triples : ∀ ε : ℝ, 0 < ε → ∀ᶠ X : ℕ in atTop,
    (Nested.count strict X 3:ℝ) ≤ ((triplePrice:ℝ)+ε)*forecast X
  close : ∀ ε : ℝ, 0 < ε → ∀ᶠ X : ℕ in atTop,
    (nearCount X:ℝ) ≤ (4*Real.log (101/99)+ε)*forecast X






end
end Calculator.ChenBridge
