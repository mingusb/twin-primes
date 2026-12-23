import BrunMomentPrice
import WeightDigitData

namespace PrimeWindows.Brun.Running
open Finset PrimeWindows.checks Real Repair Endpoint
noncomputable section
set_option maxHeartbeats 3500000
set_option maxRecDepth 12000

open Table19
attribute [local irreducible] Sample.Four Compensated.pairs partialSum common bothPrimes

def unitAt (w i : ℕ) := 10^(w-i)
def left (n w i : ℕ) := n / unitAt w i * unitAt w i
def right (n w i : ℕ) := left n w i + unitAt w i

def Recorded (n w i m : ℕ) : Prop := m / unitAt w i = n / unitAt w i
def Digits (i j k : ℕ) : Prop :=
  Recorded original17 31 i (bothPrimes (10^17)) ∧
  Recorded original18 33 j (bothPrimes (10^18)) ∧
  Recorded original19 35 k (bothPrimes (10^19))

theorem Moments_to_Digits (m : Moments) (i j k : ℕ) : Digits i j k := by
  unfold Digits
  rw [m.1,m.2.1,m.2.2]
  exact ⟨rfl,rfl,rfl⟩

theorem ends {a i w n : ℕ} (q : Recorded a w i n) :
    (left a w i:ℝ) ≤ (n:ℝ) ∧ (n:ℝ) < right a w i := by
  unfold Recorded at q
  unfold right left
  rw [←q]
  have p : 0 < unitAt w i := by unfold unitAt; positivity
  have h := Nat.mod_add_div n (unitAt w i)
  rw [Nat.mul_comm] at h
  have h' := Nat.mod_lt n p
  exact ⟨by exact_mod_cast Nat.div_mul_le_self n (unitAt w i),
    by exact_mod_cast (show n < n / unitAt w i * unitAt w i + unitAt w i by omega)⟩

def lowerPenalty (i j k : ℕ) :=
  tax first.u second.u (left original17 31 i) (right original18 33 j) (right original19 35 k)
def upperPenalty (i j k : ℕ) :=
  -tax first.v second.v (right original17 31 i) (left original18 33 j) (left original19 35 k)

theorem losses {i j k : ℕ} (s : Digits i j k) :
    lowCost ≤ lowerPenalty i j k ∧ highCost ≤ upperPenalty i j k := by
  have a := ends s.1
  have b := ends s.2.1
  have c := ends s.2.2
  unfold lowCost highCost lowerPenalty upperPenalty tax
  norm_num only [first,second,Nat.cast_ofNat] at a b c ⊢
  constructor
  · linarith only [a.1,b.2,c.2]
  · linarith only [a.2,b.1,c.1]

#print axioms losses

end
end PrimeWindows.Brun.Running
