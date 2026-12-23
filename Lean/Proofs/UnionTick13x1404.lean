module
public import UnionPrice

@[expose] public section

namespace PrimeWindows.Regions.UnionPrice
set_option maxRecDepth 8000
set_option maxHeartbeats 28000000
theorem r13_1404 : total 1404 1420 1440 = 581691135 := by decide +kernel
theorem r13_1420 : total 1420 1436 1440 = 586484121 := by decide +kernel
theorem r13_1436 : total 1436 1440 1440 = 147299675 := by decide +kernel
end PrimeWindows.Regions.UnionPrice
