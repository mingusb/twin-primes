import PhaseCore

namespace Calculator.Interval

set_option maxHeartbeats 60000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 400000
set_option Elab.async false

theorem maskCase74 : frame 74 = true := by decide +kernel
theorem maskCase75 : frame 75 = true := by decide +kernel
theorem maskCase76 : frame 76 = true := by decide +kernel
theorem maskCase77 : frame 77 = true := by decide +kernel
theorem maskCase78 : frame 78 = true := by decide +kernel

end Calculator.Interval
