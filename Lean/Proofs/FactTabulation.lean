module
public import FactFive

@[expose] public section


/-! Universal first-failure accounting. Only rules with proofs of prime
preservation are allowed in the lower bound. No independence assumption. -/
namespace ShiftTest.Facts
open Finset Classical
noncomputable section

structure Rule where
  pass : ℕ → Prop
  sound : ∀ n : ℕ, n.Prime → pass n










end
end ShiftTest.Facts
