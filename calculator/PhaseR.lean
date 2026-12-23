import PhaseCore

namespace Calculator.Interval

set_option maxHeartbeats 60000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 400000
set_option Elab.async false

theorem maskCase99 : frame 99 = true := by decide +kernel
theorem maskCase100 : frame 100 = true := by decide +kernel
theorem maskCase101 : frame 101 = true := by decide +kernel
theorem maskCase102 : frame 102 = true := by decide +kernel
theorem maskCase103 : frame 103 = true := by decide +kernel

end Calculator.Interval
