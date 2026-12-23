import ClumpDecode

namespace GapTwo.Clump
open Strip Strip.Survivor Finset Filter Real Classical
open ArithmeticFunction hiding log
open scoped Topology
open Strip.Survivor.Ordinary
open Strip.Triple (Y yp yl y_top)
open Wu2004MeanValue MathlibNt.SieveTheory.LinearSieve
open GapTwo.Screen
noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 800000
theorem computed3 : coeff 100 3 400 = 1804220080877346466454011443 := by
  rw [decode _ _ (by decide) (B:=10^40) (by decide +kernel)]
  decide +kernel

theorem computed4 : coeff 100 4 300 = 649980025409484700417359767183916648 := by
  rw [decode _ _ (by decide) (B:=10^40) (by decide +kernel)]
  decide +kernel

#print axioms computed3
#print axioms computed4
end
end GapTwo.Clump
