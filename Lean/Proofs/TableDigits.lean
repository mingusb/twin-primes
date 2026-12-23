module
public import GapOutward

@[expose] public section

/-! Song--Yue A.20. Each pair (n,k) means the printed decimal n/10^k.
Regenerate with a20.py. The two blocks are X1 and X2 in increasing p. -/
namespace PrimeWindows.Gap.A20

abbrev DecimalEntry := ℤ × ℕ
structure Printed where
  center : DecimalEntry
  site : DecimalEntry
  radial : DecimalEntry
  arithmetic : DecimalEntry
  absolute : DecimalEntry


end PrimeWindows.Gap.A20
