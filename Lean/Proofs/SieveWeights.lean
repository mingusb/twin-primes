module
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset

@[expose] public section


namespace SieveWeights





section
variable {K I : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]



end

variable {A B : Type*} [LinearOrder B] (score : A → B)

def retain (w v : A) := if score w < score v then v else w

theorem retain_score (w v : A) :
    score (retain score w v) = max (score w) (score v) := by
  unfold retain
  split
  · exact (max_eq_right (le_of_lt ‹_›)).symm
  · exact (max_eq_left (le_of_not_gt ‹_›)).symm


end SieveWeights
