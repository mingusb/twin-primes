module
public import UnionPrice

@[expose] public section

namespace PrimeWindows.Regions.UnionPrice
set_option maxRecDepth 8000
set_option maxHeartbeats 28000000
theorem r13_1212 : total 1212 1228 1440 = 551490594 := by decide +kernel
theorem r13_1228 : total 1228 1244 1440 = 499356069 := by decide +kernel
theorem r13_1244 : total 1244 1260 1440 = 436049322 := by decide +kernel
theorem r13_1260 : total 1260 1276 1440 = 372939847 := by decide +kernel
end PrimeWindows.Regions.UnionPrice
