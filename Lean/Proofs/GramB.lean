module
public import GramTables

@[expose] public section


namespace PrimeWindows.Gap.Form
open Finset Schur Bare.Price
set_option maxRecDepth 12000
set_option maxHeartbeats 2600000

set_option maxHeartbeats 65000000

theorem rowB0 : batch (B original sk) L1_ 0 8 = true := by decide +kernel
theorem rowB1 : batch (B original sk) L1_ 8 8 = true := by decide +kernel
theorem rowB2 : batch (B original sk) L1_ 16 8 = true := by decide +kernel
theorem rowB3 : batch (B original sk) L1_ 24 8 = true := by decide +kernel
theorem rowB4 : batch (B original sk) L1_ 32 8 = true := by decide +kernel
theorem rowB5 : batch (B original sk) L1_ 40 8 = true := by decide +kernel
theorem rowB6 : batch (B original sk) L1_ 48 8 = true := by decide +kernel
theorem rowB7 : batch (B original sk) L1_ 56 8 = true := by decide +kernel
theorem rowB8 : batch (B original sk) L1_ 64 8 = true := by decide +kernel
theorem rowB9 : batch (B original sk) L1_ 72 8 = true := by decide +kernel
theorem rowB10 : batch (B original sk) L1_ 80 8 = true := by decide +kernel
theorem rowB11 : batch (B original sk) L1_ 88 8 = true := by decide +kernel

theorem checkedB (k : ℕ) (p : k < 12) : batch (B original sk) L1_ (8*k) 8 = true := by
  interval_cases k
  · exact rowB0
  · exact rowB1
  · exact rowB2
  · exact rowB3
  · exact rowB4
  · exact rowB5
  · exact rowB6
  · exact rowB7
  · exact rowB8
  · exact rowB9
  · exact rowB10
  · exact rowB11

#print axioms checkedB
