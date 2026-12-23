import PhaseCore

namespace Calculator.Interval

set_option maxHeartbeats 60000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 400000
set_option Elab.async false

theorem maskCase79 : frame 79 = true := by decide +kernel
theorem maskCase80 : frame 80 = true := by decide +kernel
theorem maskCase81 : frame 81 = true := by decide +kernel
theorem maskCase82 : frame 82 = true := by decide +kernel
theorem maskCase83 : frame 83 = true := by decide +kernel

end Calculator.Interval
