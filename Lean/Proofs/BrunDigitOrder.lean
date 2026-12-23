module
public import BrunDigitTargets

@[expose] public section


namespace PrimeWindows.Brun.Running
open Finset PrimeWindows.checks Real Repair Endpoint
noncomputable section
set_option maxHeartbeats 3500000
set_option maxRecDepth 12000

open Table19
attribute [local irreducible] Sample.Four Compensated.pairs partialSum common bothPrimes

/-- Keeping more high digits refines a decimal interval at either end. -/
theorem nested {i j : ℕ} (n w : ℕ) (h : i ≤ j) :
    (left n w i:ℝ) ≤ left n w j ∧ (right n w j:ℝ) ≤ right n w i := by
  have tag : unitAt w j ∣ unitAt w i := Nat.pow_dvd_pow 10 (by omega)
  have hp : 0 < unitAt w j := by unfold unitAt; positivity
  have hi := (ends (show Recorded n w i n from rfl)).2
  have h' : n < right n w i := by exact_mod_cast hi
  have a : unitAt w j ∣ left n w i :=
    dvd_trans tag (dvd_mul_left _ _)
  have b : unitAt w j ∣ right n w i := dvd_add a tag
  obtain ⟨u,hu⟩ := a
  obtain ⟨v,hv⟩ := b
  have low : u ≤ n / unitAt w j := by
    rw [Nat.le_div_iff_mul_le hp, Nat.mul_comm,←hu]
    exact Nat.div_mul_le_self .. 
  have high : n / unitAt w j < v := by
    rw [Nat.div_lt_iff_lt_mul hp, Nat.mul_comm,←hv]
    exact h'
  constructor
  · apply Nat.cast_le.mpr
    rw [hu,Nat.mul_comm]
    exact Nat.mul_le_mul_right _ low
  · apply Nat.cast_le.mpr
    rw [hv,Nat.mul_comm]
    simpa only [right,left,Nat.succ_mul] using Nat.mul_le_mul_right (unitAt w j) high

theorem cheaper {i j k l m n : ℕ} (a : i≤l) (b : j≤m) (c : k≤n) :
    lowerPenalty l m n ≤ lowerPenalty i j k ∧ upperPenalty l m n ≤ upperPenalty i j k := by
  have x := nested original17 31 a
  have y := nested original18 33 b
  have z := nested original19 35 c
  unfold lowerPenalty upperPenalty tax
  norm_num only [first,second,Nat.cast_ofNat] at x y z ⊢
  constructor
  · linarith only [x.1,y.2,z.2]
  · linarith only [x.2,y.1,z.1]



end
end PrimeWindows.Brun.Running
