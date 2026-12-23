import ShapeSheet

namespace GapTwo.Shape
open Strip Strip.Survivor Finset Filter Real Classical
open ArithmeticFunction hiding log
open scoped Topology
open Strip.Survivor.Ordinary
open Strip.Triple (Y yp yl y_top)
open Wu2004MeanValue MathlibNt.SieveTheory.LinearSieve
open GapTwo.Screen
open GapTwo.Linear (rad baseSet kept)
open Strip.Triple (atLog)
open GapTwo.Quartic
noncomputable section

set_option maxHeartbeats 2000000 in
theorem benchmark :
    0.5428708 < fraction 1 ∧ fraction 1 < 0.5428709 ∧
    bill 1 < 0.060324 ∧ 0.0371942 < limit 1 ∧ limit 1 < 0.0371943 ∧
    0.06851 < Slide.target 1 ∧ Slide.target 1 < 0.06852 ∧
    0.00455 < 0.04 * Slide.row 1 - bill 1 := by
  norm_num [limit,Slide.target,bill,fraction,total,firstSum,secondSum,polynomial,base,
    Nat.choose_eq_descFactorial_div_factorial,Nat.descFactorial,Nat.factorial,cells,Quartic.depth,
    stepSize,Slide.row,Slide.certified,Slide.partialGain,Slide.burden,sum_range_succ,max_def]

set_option maxHeartbeats 2000000 in
theorem percent :
    0.9925447 < fraction 0.01 ∧ fraction 0.01 < 0.9925448 ∧
    bill 0.01 < 0.000000110292 ∧
    5.52835 / 1000000 < limit 0.01 ∧ limit 0.01 < 5.52836 / 1000000 ∧
    0.000000009409 < (6/1000000) * Slide.row 0.01 - bill 0.01 := by
  norm_num [limit,bill,fraction,total,firstSum,secondSum,polynomial,base,
    Nat.choose_eq_descFactorial_div_factorial,Nat.descFactorial,Nat.factorial,cells,Quartic.depth,
    stepSize,Slide.row,Slide.certified,Slide.partialGain,Slide.burden,sum_range_succ,max_def]

#print axioms benchmark
#print axioms percent
end
end GapTwo.Shape
