import PhaseCore

namespace Calculator.Interval

set_option maxHeartbeats 60000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 400000
set_option Elab.async false

theorem maskCase29 : frame 29 = true := by decide +kernel
theorem maskCase30 : frame 30 = true := by decide +kernel
theorem maskCase31 : frame 31 = true := by decide +kernel
theorem maskCase32 : frame 32 = true := by decide +kernel
theorem maskCase33 : frame 33 = true := by decide +kernel

end Calculator.Interval
