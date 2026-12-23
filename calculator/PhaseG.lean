import PhaseCore

namespace Calculator.Interval

set_option maxHeartbeats 60000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 400000
set_option Elab.async false

theorem maskCase44 : frame 44 = true := by decide +kernel
theorem maskCase45 : frame 45 = true := by decide +kernel
theorem maskCase46 : frame 46 = true := by decide +kernel
theorem maskCase47 : frame 47 = true := by decide +kernel
theorem maskCase48 : frame 48 = true := by decide +kernel

end Calculator.Interval
