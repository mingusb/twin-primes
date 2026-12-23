import PhaseCore

namespace Calculator.Interval

set_option maxHeartbeats 60000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 400000
set_option Elab.async false

theorem maskCase34 : frame 34 = true := by decide +kernel
theorem maskCase35 : frame 35 = true := by decide +kernel
theorem maskCase36 : frame 36 = true := by decide +kernel
theorem maskCase37 : frame 37 = true := by decide +kernel
theorem maskCase38 : frame 38 = true := by decide +kernel

end Calculator.Interval
