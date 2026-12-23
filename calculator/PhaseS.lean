import PhaseCore

namespace Calculator.Interval

set_option maxHeartbeats 60000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 400000
set_option Elab.async false

theorem maskCase104 : frame 104 = true := by decide +kernel
theorem maskCase105 : frame 105 = true := by decide +kernel
theorem maskCase106 : frame 106 = true := by decide +kernel
theorem maskCase107 : frame 107 = true := by decide +kernel
theorem maskCase108 : frame 108 = true := by decide +kernel

end Calculator.Interval
