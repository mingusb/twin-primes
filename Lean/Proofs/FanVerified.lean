module
public import FanCheck

@[expose] public section


namespace Calculator.Fan
open PrimeWindows.Regions
set_option maxHeartbeats 1300000

open Calculator.Cone
noncomputable section

open Switch
set_option maxRecDepth 16000
set_option maxHeartbeats 40000000

theorem good30 : Passed true 0 14931378000 piece30Pts piece30Fan := by
  apply passed (by decide) piece30_shape
  decide +kernel

theorem good31 : Passed true 1 12718286468653213480032000 piece31Pts piece31Fan := by
  apply passed (by decide) piece31_shape
  decide +kernel

theorem good32 : Passed true 2 7248828510000 piece32Pts piece32Fan := by
  apply passed (by decide) piece32_shape
  decide +kernel

theorem good40 : Passed false 0 3024 piece40Pts piece40Fan := by
  apply passed (by decide) piece40_shape
  decide +kernel

theorem good41 : Passed false 1 3024 piece41Pts piece41Fan := by
  apply passed (by decide) piece41_shape
  decide +kernel

theorem good42 : Passed false 2 3024 piece42Pts piece42Fan := by
  apply passed (by decide) piece42_shape
  decide +kernel
