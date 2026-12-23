module
public import TableDigitCheck
public import TableScores

@[expose] public section


/-! Move the integer checks to the real-valued sum. The proof inflates
positive errors only. Signed centers are rounded outwards, never multiplied
by a safety factor. -/
namespace PrimeWindows.Gap.A20
open FiniteRows Recompute
noncomputable section
set_option maxHeartbeats 900000

def shown (z : DecimalEntry) : ℝ := (z.1:ℝ) / 10^z.2
def unit (z : DecimalEntry) : ℝ := 1 / 10^z.2
def top (z : DecimalEntry) := shown z + unit z







end
end PrimeWindows.Gap.A20
