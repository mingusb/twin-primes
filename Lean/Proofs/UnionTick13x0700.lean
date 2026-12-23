module
public import UnionPrice

@[expose] public section

namespace PrimeWindows.Regions.UnionPrice
set_option maxRecDepth 8000
set_option maxHeartbeats 28000000
theorem r13_700 : total 700 716 1440 = 931421697 := by decide +kernel
theorem r13_716 : total 716 732 1440 = 959586904 := by decide +kernel
theorem r13_732 : total 732 748 1440 = 1002864325 := by decide +kernel
theorem r13_748 : total 748 764 1440 = 1060653635 := by decide +kernel
end PrimeWindows.Regions.UnionPrice
