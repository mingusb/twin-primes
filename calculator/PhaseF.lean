import PhaseCore

namespace Calculator.Interval

set_option maxHeartbeats 60000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 400000
set_option Elab.async false

theorem maskCase39 : frame 39 = true := by decide +kernel
theorem maskCase40 : frame 40 = true := by decide +kernel
theorem maskCase41 : frame 41 = true := by decide +kernel
theorem maskCase42 : frame 42 = true := by decide +kernel
theorem maskCase43 : frame 43 = true := by decide +kernel

end Calculator.Interval
