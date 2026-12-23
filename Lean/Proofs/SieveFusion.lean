module
public import SieveComposition
public import Mathlib.Tactic.Primality.Lucas

@[expose] public section


/-! A plug-in can expose its separate tests on q*r-2 and r, or provide
a bound for one factor q or a bound on the entire interval. The master
plan uses all three levels, in this order. -/
namespace SieveFusion
open SieveKit SieveExchange ShiftTest.Facts Mathlib.Tactic.Primality

def fermat (a : ℕ) : Screen where
  keep n := decide (n ∣ a ∨ powMod a (n-1) n = 1%n)
  safe p _ hp := decide_eq_true (by
    rw [powMod_def]
    exact prime_passes hp [a] a (by simp))

theorem same_test (n a : ℕ) : (fermat a).keep n = true ↔ passesBase a n := by
  simp [fermat,powMod_def,passesBase,Nat.ModEq]

structure Plan where
  left : List Screen := []
  right : List Screen := []
  columns : List Cost := []
  windows : List Method := []





/-- Every registered plug-in is retained. The condition permits
reordering, de-duplication and extension in the same operation. -/
structure Includes (a b : Plan) : Prop where
  left : ∀ t ∈ a.left, t ∈ b.left
  right : ∀ t ∈ a.right, t ∈ b.right
  columns : ∀ c ∈ a.columns, c ∈ b.columns
  windows : ∀ m ∈ a.windows, m ∈ b.windows





#print axioms same_test
end SieveFusion
