import PhaseCore

namespace Calculator.Interval

set_option maxHeartbeats 60000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 400000
set_option Elab.async false

theorem maskCase94 : frame 94 = true := by decide +kernel
theorem maskCase95 : frame 95 = true := by decide +kernel
theorem maskCase96 : frame 96 = true := by decide +kernel
theorem maskCase97 : frame 97 = true := by decide +kernel
theorem maskCase98 : frame 98 = true := by decide +kernel

end Calculator.Interval
