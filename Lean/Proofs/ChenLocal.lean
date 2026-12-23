module
public import ChenCosts

@[expose] public section

/-! Separate the contributions of the two finite grids, the independent
prime product boxes, and the thin strip at exponent 1/2. See chen.md.
This file does not postulate global axioms for the analytic estimates. -/
namespace Calculator.ChenBridge.Local
open ShiftTest PrimeWindows.Benchmark Finset ArithmeticFunction Filter
open Classical
noncomputable section

def first (X : ℕ) := (primes X).filter fun p => 2*X+2 < (p+2).minFac^7
def removed (X : ℕ) := (first X).filter fun p => ¬ Nested.keep strict X p


def startPrice : ℝ :=
  7/2 * Real.log 3 + (ChenGrid.initialSum 896:ℝ) / ChenGrid.scale

def removalPrice : ℝ :=
  4*Real.log 2 + 2*Real.log (9/7) - (ChenGrid.quotientSum 896:ℝ) / ChenGrid.scale


/-- Two disjoint parts of the close strip. The second starts at 1/2 - 1/k.
The definition compares powers of the actual product. -/
def edge (k p : ℕ) := (p+2)^(k-2) ≤ (p+2).minFac^(2*k)
def strip (X : ℕ) := (semiRows X).filter fun p => closeFactors (p+2)
def thin (k X : ℕ) := ((strip X).filter (edge k)).card
def inner (k X : ℕ) := ((strip X).filter fun p => ¬ edge k p).card




/-- Each statement below is an external analytic estimate, with
arbitrarily small slack. K must be independent of the edge width. -/
structure Estimates : Prop where
  initial : ∀ ε : ℝ, 0 < ε → ∀ᶠ X : ℕ in atTop,
    (startPrice-ε)*forecast X ≤ (first X).card
  loss : ∀ ε : ℝ, 0 < ε → ∀ᶠ X : ℕ in atTop,
    ((removed X).card:ℝ) ≤ (removalPrice+ε)*forecast X
  products : ∀ ε : ℝ, 0 < ε → ∀ᶠ X : ℕ in atTop,
    (Nested.count strict X 3:ℝ) ≤ ((triplePrice:ℝ)+ε)*forecast X
  interior : ∀ k : ℕ, 201 ≤ k → ∀ ε : ℝ, 0 < ε → ∀ᶠ X : ℕ in atTop,
    (inner k X:ℝ) ≤ ((4+8/(k:ℝ))*Real.log (101/99)+ε)*forecast X
  edgeBound : ∃ K : ℝ, 0 ≤ K ∧ ∀ k : ℕ, 201 ≤ k →
    ∀ ε : ℝ, 0 < ε → ∀ᶠ X : ℕ in atTop, (thin k X:ℝ) ≤ (K/k+ε)*forecast X


end
end Calculator.ChenBridge.Local
