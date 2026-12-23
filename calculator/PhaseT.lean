import PhaseCore

namespace Calculator.Interval

set_option maxHeartbeats 60000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 400000
set_option Elab.async false

theorem maskCase109 : frame 109 = true := by decide +kernel
theorem maskCase110 : frame 110 = true := by decide +kernel
theorem maskCase111 : frame 111 = true := by decide +kernel
theorem maskCase112 : frame 112 = true := by decide +kernel
theorem maskCase113 : frame 113 = true := by decide +kernel

end Calculator.Interval
