import PhaseCore

namespace Calculator.Interval

set_option maxHeartbeats 60000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 400000
set_option Elab.async false

theorem maskCase49 : frame 49 = true := by decide +kernel
theorem maskCase50 : frame 50 = true := by decide +kernel
theorem maskCase51 : frame 51 = true := by decide +kernel
theorem maskCase52 : frame 52 = true := by decide +kernel
theorem maskCase53 : frame 53 = true := by decide +kernel

end Calculator.Interval
