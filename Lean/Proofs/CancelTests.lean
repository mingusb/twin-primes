module
public import CancelCells
public import CutChart

@[expose] public section


namespace Calculator.Added
open PrimeWindows.Regions Calculator.Cone Calculator.Fan
open Set
noncomputable section
set_option maxHeartbeats 2000000

open Cancel Offset
set_option maxRecDepth 16000
set_option maxHeartbeats 40000000

theorem good30 : Offset.Passed (Cancel.support 3 0) 1008 region30Pts region30Fan := by
  apply Offset.passed (by decide) region30_shape
  decide +kernel

theorem good31 : Offset.Passed (Cancel.support 3 1) 1008 region31Pts region31Fan := by
  apply Offset.passed (by decide) region31_shape
  decide +kernel

theorem good32 : Offset.Passed (Cancel.support 3 2) 504 region32Pts region32Fan := by
  apply Offset.passed (by decide) region32_shape
  decide +kernel

theorem good40 : Offset.Passed (Cancel.support 4 0) 504 region40Pts region40Fan := by
  apply Offset.passed (by decide) region40_shape
  decide +kernel

theorem good41 : Offset.Passed (Cancel.support 4 1) 504 region41Pts region41Fan := by
  apply Offset.passed (by decide) region41_shape
  decide +kernel

theorem good42 : Offset.Passed (Cancel.support 4 2) 504 region42Pts region42Fan := by
  apply Offset.passed (by decide) region42_shape
  decide +kernel

theorem good52 : Offset.Passed (Cancel.support 5 2) 1512 region52Pts region52Fan := by
  apply Offset.passed (by decide) region52_shape
  decide +kernel
