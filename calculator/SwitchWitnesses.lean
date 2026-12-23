import SwitchBothStrict

namespace Calculator.Switching
open PrimeWindows PrimeWindows.Benchmark PrimeWindows.Triple PrimeWindows.TwinBins
open Finset Classical Real Filter
noncomputable section
set_option maxHeartbeats 1000000
set_option maxRecDepth 5000

variable {x n r s q : ℕ} {L : List ℝ} {z u v : ℝ}


namespace Example
set_option maxHeartbeats 100000
def Improved20 (x : ℕ) :=
  new20 x < (TwinCharge.trial x).pairs x + payment (TwinCharge.trial x).next x
def Improved21 (x : ℕ) :=
  new21 x < charges x + Marked.singles x + ChenCharge.extra x

theorem lift20 (x n : ℕ) (m : n ∈ TwinBins.starts x ∧ oldFee (TwinCharge.trial x) n = 5 ∧
    newFee (TwinCharge.trial x) n = 0) : Improved20 x :=
  total20_aux x n m.1 ((m.2.2.trans_lt (by norm_num : (0:ℝ)<5)).trans_eq m.2.1.symm)

theorem lift21 (x n : ℕ) (m : n ∈ ChenCharge.supp x ∧ ChenCharge.j x n = 1 ∧
    fee21 x n = 0 ∧ ChenCharge.weight x n ≤ -2 ∧ (ChenCharge.fac n).card = 4) :
    Improved21 x := total21_aux x n m.1 m.2.1 m.2.2.1

attribute [local irreducible] Improved20 Improved21

theorem total20 : Improved20 X := lift20 X P strict
theorem total21 : Improved21 5005 := lift21 5005 5003 strict21

#print axioms total20
#print axioms total21
end Example

end
end Calculator.Switching
