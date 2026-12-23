import PaperRoutes
import CancelWindow
import MeasuredSignals

namespace Calculator.BenchSignals
noncomputable section
open PrimeWindows PrimeWindows.Benchmark PrimeWindows.Regions SieveDigits
open Switching.More GroupPrice.Bonus
set_option maxHeartbeats 1600000

theorem inputs_live :
    directTripleCredit ≤ SinglePrice.saving ∧ bothSixCredits ≤ Switching.More.credit :=
  ⟨SinglePrice.dense_cells, refund⟩

theorem displayed :
    1.288202979676815 ≤ fullPool K bothSixCredits directTripleCredit ∧
    fullPool K bothSixCredits directTripleCredit < 1.288202979676816 ∧
    1.288597718360015 ≤ fullPool K bothSixCredits ChenCharge.denseJ ∧
    fullPool K bothSixCredits ChenCharge.denseJ < 1.288597718360016 := by
  norm_num [fullPool,directTripleCredit,bothSixCredits,K,ChenCharge.denseJ]

theorem carried :
    missingAtNine (groupCredit 0.00147003) strong = 0.004235684386177 ∧
    missingAtNine (groupCredit 0.00147003) light = 0.007788332534977 := by
  norm_num [missingAtNine,groupCredit,strong,light]

#print axioms inputs_live
#print axioms displayed
#print axioms carried
end
end Calculator.BenchSignals
