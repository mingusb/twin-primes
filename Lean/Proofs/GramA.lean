module
public import GramTables

@[expose] public section


namespace PrimeWindows.Gap.Form
open Finset Schur Bare.Price
set_option maxRecDepth 12000
set_option maxHeartbeats 2600000

set_option maxHeartbeats 65000000

theorem rowA0 : batch (A original) L0_ 0 8 = true := by decide +kernel
theorem rowA1 : batch (A original) L0_ 8 8 = true := by decide +kernel
theorem rowA2 : batch (A original) L0_ 16 8 = true := by decide +kernel
theorem rowA3 : batch (A original) L0_ 24 8 = true := by decide +kernel
theorem rowA4 : batch (A original) L0_ 32 8 = true := by decide +kernel
theorem rowA5 : batch (A original) L0_ 40 8 = true := by decide +kernel
theorem rowA6 : batch (A original) L0_ 48 8 = true := by decide +kernel
theorem rowA7 : batch (A original) L0_ 56 8 = true := by decide +kernel
theorem rowA8 : batch (A original) L0_ 64 8 = true := by decide +kernel
theorem rowA9 : batch (A original) L0_ 72 8 = true := by decide +kernel
theorem rowA10 : batch (A original) L0_ 80 8 = true := by decide +kernel
theorem rowA11 : batch (A original) L0_ 88 8 = true := by decide +kernel

theorem checkedA (k : ℕ) (p : k < 12) : batch (A original) L0_ (8*k) 8 = true := by
  interval_cases k
  · exact rowA0
  · exact rowA1
  · exact rowA2
  · exact rowA3
  · exact rowA4
  · exact rowA5
  · exact rowA6
  · exact rowA7
  · exact rowA8
  · exact rowA9
  · exact rowA10
  · exact rowA11

#print axioms checkedA
