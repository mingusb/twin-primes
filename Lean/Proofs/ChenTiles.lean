module
public import ChenChart

@[expose] public section


/-! Certify one common choice of the distinguished prime on a whole
triangle from rational tests at its three vertices. We only need the
chosen level to be admissible inside, not to be the maximum there. -/
namespace Calculator.ChenBridge.Triangle
open MeasureTheory Set Aggregate.Price
noncomputable section

def maxLevel (p : Pt) :=
  max (atPrime p.1) (max (atPrime p.2) (atPrime (1-p.1-p.2)))

def good (last : Bool) (p : Pt) : Prop :=
  0 < p.1 ∧ 0 < p.2 ∧ 0 < 1-p.1-p.2 ∧ 0 < maxLevel p ∧
    maxLevel p ≤ atPrime (if last then 1-p.1-p.2 else p.2)

def checked (T : Tri) (last : Bool) : Prop :=
  jac T ≠ 0 ∧ good last T.1 ∧ good last T.2.1 ∧ good last T.2.2

instance (p : Pt) (b : Bool) : Decidable (good b p) := by unfold good; infer_instance
instance (T : Tri) (b : Bool) : Decidable (checked T b) := by unfold checked; infer_instance


def z (v : Plane) := 1-v 0-v 1


variable {v : Plane}















end
end Calculator.ChenBridge.Triangle
