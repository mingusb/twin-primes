import BrunDigitOrder

namespace PrimeWindows.Brun.Running
open Finset PrimeWindows.checks Real Repair Endpoint
noncomputable section
set_option maxHeartbeats 3500000
set_option maxRecDepth 12000

open Table19
attribute [local irreducible] Sample.Four Compensated.pairs partialSum common bothPrimes
theorem need34 {i j k : ℕ} (h : lowerPenalty i j k ≤ 6723.398140312167) :
    34 ≤ i+j+k := by
  by_contra small
  have cases :
      (i≤8 ∧ j≤33 ∧ k≤33) ∨
      (i≤33 ∧ j≤11 ∧ k≤33) ∨
      (i≤33 ∧ j≤33 ∧ k≤11) ∨
      (i≤9 ∧ j≤12 ∧ k≤12) := by omega
  rcases cases with ⟨a,b,c⟩ | ⟨a,b,c⟩ | ⟨a,b,c⟩ | ⟨a,b,c⟩
  · have bad : 6723.398140312167 < lowerPenalty 8 33 33 := by
      norm_num [lowerPenalty,tax,right,left,unitAt,original17,original18,original19,first,second]
    exact (not_lt_of_ge ((cheaper a b c).1.trans h)) bad
  · have bad : 6723.398140312167 < lowerPenalty 33 11 33 := by
      norm_num [lowerPenalty,tax,right,left,unitAt,original17,original18,original19,first,second]
    exact (not_lt_of_ge ((cheaper a b c).1.trans h)) bad
  · have bad : 6723.398140312167 < lowerPenalty 33 33 11 := by
      norm_num [lowerPenalty,tax,right,left,unitAt,original17,original18,original19,first,second]
    exact (not_lt_of_ge ((cheaper a b c).1.trans h)) bad
  · have bad : 6723.398140312167 < lowerPenalty 9 12 12 := by
      norm_num [lowerPenalty,tax,right,left,unitAt,original17,original18,original19,first,second]
    exact (not_lt_of_ge ((cheaper a b c).1.trans h)) bad

#print axioms need34

theorem need30 {i j k : ℕ} (h : lowerPenalty i j k ≤ 209483.398140312167) :
    30 ≤ i+j+k := by
  by_contra small
  have cases :
      (i≤7 ∧ j≤29 ∧ k≤29) ∨
      (i≤29 ∧ j≤9 ∧ k≤29) ∨
      (i≤29 ∧ j≤29 ∧ k≤9) ∨
      (i≤8 ∧ j≤10 ∧ k≤11) ∨
      (i≤8 ∧ j≤11 ∧ k≤10) ∨
      (i≤9 ∧ j≤10 ∧ k≤10) := by omega
  rcases cases with ⟨a,b,c⟩ | ⟨a,b,c⟩ | ⟨a,b,c⟩ | ⟨a,b,c⟩ | ⟨a,b,c⟩ | ⟨a,b,c⟩
  · have bad : 209483.398140312167 < lowerPenalty 7 29 29 := by
      norm_num [lowerPenalty,tax,right,left,unitAt,original17,original18,original19,first,second]
    exact (not_lt_of_ge ((cheaper a b c).1.trans h)) bad
  · have bad : 209483.398140312167 < lowerPenalty 29 9 29 := by
      norm_num [lowerPenalty,tax,right,left,unitAt,original17,original18,original19,first,second]
    exact (not_lt_of_ge ((cheaper a b c).1.trans h)) bad
  · have bad : 209483.398140312167 < lowerPenalty 29 29 9 := by
      norm_num [lowerPenalty,tax,right,left,unitAt,original17,original18,original19,first,second]
    exact (not_lt_of_ge ((cheaper a b c).1.trans h)) bad
  · have bad : 209483.398140312167 < lowerPenalty 8 10 11 := by
      norm_num [lowerPenalty,tax,right,left,unitAt,original17,original18,original19,first,second]
    exact (not_lt_of_ge ((cheaper a b c).1.trans h)) bad
  · have bad : 209483.398140312167 < lowerPenalty 8 11 10 := by
      norm_num [lowerPenalty,tax,right,left,unitAt,original17,original18,original19,first,second]
    exact (not_lt_of_ge ((cheaper a b c).1.trans h)) bad
  · have bad : 209483.398140312167 < lowerPenalty 9 10 10 := by
      norm_num [lowerPenalty,tax,right,left,unitAt,original17,original18,original19,first,second]
    exact (not_lt_of_ge ((cheaper a b c).1.trans h)) bad

#print axioms need30

theorem need24 {i j k : ℕ} (h : upperPenalty i j k ≤ 7251703.101726405791) :
    24 ≤ i+j+k := by
  by_contra small
  have cases :
      (i≤6 ∧ j≤23 ∧ k≤23) ∨
      (i≤23 ∧ j≤7 ∧ k≤23) ∨
      (i≤23 ∧ j≤23 ∧ k≤8) := by omega
  rcases cases with ⟨a,b,c⟩ | ⟨a,b,c⟩ | ⟨a,b,c⟩
  · have bad : 7251703.101726405791 < upperPenalty 6 23 23 := by
      norm_num [upperPenalty,tax,right,left,unitAt,original17,original18,original19,first,second]
    exact (not_lt_of_ge ((cheaper a b c).2.trans h)) bad
  · have bad : 7251703.101726405791 < upperPenalty 23 7 23 := by
      norm_num [upperPenalty,tax,right,left,unitAt,original17,original18,original19,first,second]
    exact (not_lt_of_ge ((cheaper a b c).2.trans h)) bad
  · have bad : 7251703.101726405791 < upperPenalty 23 23 8 := by
      norm_num [upperPenalty,tax,right,left,unitAt,original17,original18,original19,first,second]
    exact (not_lt_of_ge ((cheaper a b c).2.trans h)) bad

#print axioms need24

end
end PrimeWindows.Brun.Running
