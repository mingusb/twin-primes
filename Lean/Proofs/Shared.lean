module
public import Strip.TripleSpec
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

@[expose] public section

/-!
Identical definitions for the analytic and calculator proof environments.
The baseline is the sum on integers. The second sum uses only prime starts.
-/
namespace GapTwo.Shared
open Finset ArithmeticFunction Filter Classical
noncomputable section




def Goal : Prop := ∀ k : ℕ, ∃ p > k, Nat.Prime p ∧ Nat.Prime (p+2)


end
end GapTwo.Shared
