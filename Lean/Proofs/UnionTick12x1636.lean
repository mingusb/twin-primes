module
public import UnionPrice

@[expose] public section

namespace PrimeWindows.Regions.UnionPrice
set_option maxRecDepth 8000
set_option maxHeartbeats 28000000
theorem r12_1636 : total 1636 1652 1680 = 638966 := by decide +kernel
theorem r12_1652 : total 1652 1668 1680 = 115633 := by decide +kernel
theorem r12_1668 : total 1668 1680 1680 = 3266 := by decide +kernel
end PrimeWindows.Regions.UnionPrice
