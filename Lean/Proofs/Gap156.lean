module
public import GapExchange

@[expose] public section


/-! Song and Yue, Hexagon 2612.03065v1, Theorem 3.1116 and
Corollary 3.1118. The analytic statement is an explicit premise.
All 34 residues and the conversion to consecutive gaps are checked here. -/
namespace PrimeWindows.Gap
open Finset
def h34 : Finset ℕ :=
  [0,2,6,12,14,20,24,30,32,42,44,54,56,62,66,72,74,80,84,90,96,102,104,
   110,116,122,126,132,140,144,146,150,152,156].toFinset

set_option maxHeartbeats 1600000 in
theorem check34 : Admissible h34 := by
  apply lift_check
  decide +kernel

theorem data34 :
    h34.card = 34 ∧ 0 ∈ h34 ∧ 156 ∈ h34 ∧
    (∀ h ∈ h34, h ≤ 156) ∧
    (∀ i ∈ h34, ∀ j ∈ h34, 154 < j-i → i = 0 ∧ j = 156) := by
  decide +kernel




#print axioms check34
end PrimeWindows.Gap

namespace PrimeWindows.Benchmark
open PrimeWindows.Gap ShiftTest


end PrimeWindows.Benchmark
