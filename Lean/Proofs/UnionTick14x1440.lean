module
public import UnionPrice

@[expose] public section

namespace PrimeWindows.Regions.UnionPrice
set_option maxRecDepth 8000
set_option maxHeartbeats 28000000
theorem r14_1440 : total 1440 1456 0 = 591657246 := by decide +kernel
theorem r14_1456 : total 1456 1472 0 = 595206220 := by decide +kernel
theorem r14_1472 : total 1472 1488 0 = 598275505 := by decide +kernel
theorem r14_1488 : total 1488 1504 0 = 600906199 := by decide +kernel
end PrimeWindows.Regions.UnionPrice
