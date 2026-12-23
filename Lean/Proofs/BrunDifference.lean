module
public import Comparable

@[expose] public section


/-! Keep the series as an actual sum. There is no upper-bound premise on it. -/
namespace PrimeWindows.Brun
open Table19 checks
noncomputable section
set_option maxHeartbeats 2000000

def common := ∑' n, paidTerm n
def gu (r : ℝ) := 1.841588849672815589536930000000 + r
def fine (r : ℝ) := 1.841558968432889135581357196149 + r

theorem difference (r : ℝ) : gu r - fine r = 0.000029881239926453955572803851 := by
  unfold gu fine
  ring




#print axioms difference
end
end PrimeWindows.Brun
