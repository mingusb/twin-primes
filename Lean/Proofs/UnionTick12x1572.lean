module
public import UnionPrice

@[expose] public section

namespace PrimeWindows.Regions.UnionPrice
set_option maxRecDepth 8000
set_option maxHeartbeats 28000000
theorem r12_1572 : total 1572 1588 1680 = 13152820 := by decide +kernel
theorem r12_1588 : total 1588 1604 1680 = 7869763 := by decide +kernel
theorem r12_1604 : total 1604 1620 1680 = 4212861 := by decide +kernel
theorem r12_1620 : total 1620 1636 1680 = 1901055 := by decide +kernel
end PrimeWindows.Regions.UnionPrice
