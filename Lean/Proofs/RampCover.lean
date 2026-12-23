module
public import RampCredit

@[expose] public section


/-! Aggregate the credit by the same adjacent partition certified for the unweighted reciprocal sum. The tail bound is exposed as an input. -/
namespace PrimeWindows.Brun
open Finset

open checks Real
noncomputable section

theorem span {u v a b l h : ℕ} {s : Book} (e : Checked u v s a b l h) :
    a ≤ b := by
  induction e with
  | run _ _ => exact Nat.le_add_right _ _
  | join _ _ x y => exact x.trans y


def finiteRemainder := partialSum Y - paidSum Y
def smoothPart := brun - finiteRemainder



end

end PrimeWindows.Brun
