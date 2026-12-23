module
public import FactErrorBudget

@[expose] public section


/-! Delete classes of products from both counts. The exact error after
cancellation counts composite predecessors rather than possible twins. -/
namespace ShiftTest.Facts
open Finset Classical ArithmeticFunction
noncomputable section

def eligiblePool (X : ℕ) (A : ℕ → Prop) :=
  (pool23 X).filter fun p => A (p+2)



def keepsPrimes (X : ℕ) (A : ℕ → Prop) :=
  ∀ p ∈ band X, (p+2).Prime → A (p+2)




def removeSmall (y n : ℕ) := y < n.minFac

theorem safe_cut {X y : ℕ} (h : y ≤ X+2) : keepsPrimes X (removeSmall y) := by
  intro p hp t
  have := (inside.mp hp).1
  rw [removeSmall,t.minFac_eq]
  omega


end
end ShiftTest.Facts
