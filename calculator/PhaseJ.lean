import PhaseCore

namespace Calculator.Interval

set_option maxHeartbeats 60000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 400000
set_option Elab.async false

theorem maskCase59 : frame 59 = true := by decide +kernel
theorem maskCase60 : frame 60 = true := by decide +kernel
theorem maskCase61 : frame 61 = true := by decide +kernel
theorem maskCase62 : frame 62 = true := by decide +kernel
theorem maskCase63 : frame 63 = true := by decide +kernel

end Calculator.Interval
