import PhaseCore

namespace Calculator.Interval

set_option maxHeartbeats 60000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 400000
set_option Elab.async false

theorem maskCase54 : frame 54 = true := by decide +kernel
theorem maskCase55 : frame 55 = true := by decide +kernel
theorem maskCase56 : frame 56 = true := by decide +kernel
theorem maskCase57 : frame 57 = true := by decide +kernel
theorem maskCase58 : frame 58 = true := by decide +kernel

end Calculator.Interval
