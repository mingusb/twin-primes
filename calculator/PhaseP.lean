import PhaseCore

namespace Calculator.Interval

set_option maxHeartbeats 60000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 400000
set_option Elab.async false

theorem maskCase89 : frame 89 = true := by decide +kernel
theorem maskCase90 : frame 90 = true := by decide +kernel
theorem maskCase91 : frame 91 = true := by decide +kernel
theorem maskCase92 : frame 92 = true := by decide +kernel
theorem maskCase93 : frame 93 = true := by decide +kernel

end Calculator.Interval
