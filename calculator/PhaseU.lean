import PhaseCore

namespace Calculator.Interval

set_option maxHeartbeats 60000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 400000
set_option Elab.async false

theorem maskCase114 : frame 114 = true := by decide +kernel
theorem maskCase115 : frame 115 = true := by decide +kernel
theorem maskCase116 : frame 116 = true := by decide +kernel
theorem maskCase117 : frame 117 = true := by decide +kernel
theorem maskCase118 : frame 118 = true := by decide +kernel

end Calculator.Interval
