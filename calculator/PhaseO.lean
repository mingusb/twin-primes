import PhaseCore

namespace Calculator.Interval

set_option maxHeartbeats 60000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 400000
set_option Elab.async false

theorem maskCase84 : frame 84 = true := by decide +kernel
theorem maskCase85 : frame 85 = true := by decide +kernel
theorem maskCase86 : frame 86 = true := by decide +kernel
theorem maskCase87 : frame 87 = true := by decide +kernel
theorem maskCase88 : frame 88 = true := by decide +kernel

end Calculator.Interval
