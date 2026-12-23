import PhaseCore

namespace Calculator.Interval

set_option maxHeartbeats 60000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 400000
set_option Elab.async false

theorem maskCase64 : frame 64 = true := by decide +kernel
theorem maskCase65 : frame 65 = true := by decide +kernel
theorem maskCase66 : frame 66 = true := by decide +kernel
theorem maskCase67 : frame 67 = true := by decide +kernel
theorem maskCase68 : frame 68 = true := by decide +kernel

end Calculator.Interval
