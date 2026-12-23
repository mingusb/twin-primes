import BrunDigits

namespace PrimeWindows.Brun.Running
open Finset PrimeWindows.checks Real Repair Endpoint
noncomputable section
set_option maxHeartbeats 3500000
set_option maxRecDepth 12000

open Table19
attribute [local irreducible] Sample.Four Compensated.pairs partialSum common bothPrimes

theorem twelve : 4017.363 < lowerPenalty 12 12 12 ∧ lowerPenalty 12 12 12 < 4017.364 := by
  norm_num [lowerPenalty,upperPenalty,tax,right,left,unitAt,original17,original18,original19,first,second]

theorem eleven : 41560.720 < lowerPenalty 11 11 11 ∧ lowerPenalty 11 11 11 < 41560.721 := by
  norm_num [lowerPenalty,upperPenalty,tax,right,left,unitAt,original17,original18,original19,first,second]

theorem nine : 3432075 < upperPenalty 9 9 9 ∧ upperPenalty 9 9 9 < 3432076 := by
  norm_num [lowerPenalty,upperPenalty,tax,right,left,unitAt,original17,original18,original19,first,second]

theorem mixed :
    lowerPenalty 10 12 12 < 6074.945 ∧ lowerPenalty 9 11 10 < 183979.495 ∧
    upperPenalty 7 8 9 < 3912179 := by
  norm_num [lowerPenalty,upperPenalty,tax,right,left,unitAt,original17,original18,original19,first,second]

theorem insufficient : 209484 < lowerPenalty 10 10 10 ∧
    34378919 < upperPenalty 8 8 8 := by
  norm_num [lowerPenalty,upperPenalty,tax,right,left,unitAt,original17,original18,original19,first,second]

#print axioms twelve
#print axioms eleven
#print axioms nine
#print axioms mixed
#print axioms insufficient

end
end PrimeWindows.Brun.Running
