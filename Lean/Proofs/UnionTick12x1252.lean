module
public import UnionPrice

@[expose] public section

namespace PrimeWindows.Regions.UnionPrice
set_option maxRecDepth 8000
set_option maxHeartbeats 28000000
theorem r12_1252 : total 1252 1268 1680 = 401532629 := by decide +kernel
theorem r12_1268 : total 1268 1284 1680 = 358332663 := by decide +kernel
theorem r12_1284 : total 1284 1300 1680 = 374588868 := by decide +kernel
theorem r12_1300 : total 1300 1316 1680 = 417207300 := by decide +kernel
end PrimeWindows.Regions.UnionPrice
