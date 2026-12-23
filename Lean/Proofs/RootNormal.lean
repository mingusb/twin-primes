module
public import RootTail

@[expose] public section


namespace PrimeWindows.Gap.RootBasis
open Finset Localize Progression Erase Form TrialBounds Filter
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 6500


open Real

theorem weight1 {p : ℕ} (hp : p.Prime) : 1 ≤ eu p := by
  have a : (1:ℝ) < p := by exact_mod_cast hp.one_lt
  exact le_add_of_nonneg_right (one_div_nonneg.mpr (by linarith))

theorem tot {Q : Finset ℕ} (pr : ∀ p ∈ Q, Nat.Prime p) :
    (↑(num Q).totient:ℝ) = ∏ p ∈ Q, ((p:ℝ)-1) := by
  have h : 0 < num Q := prod_pos fun i hi => (pr i hi).pos
  have e : (num Q).primeFactors = Q := Nat.primeFactors_prod pr
  rw [Nat.totient_eq_div_primeFactors_mul,e,
    show ∏ p ∈ Q, p = num Q from rfl,Nat.div_self h,one_mul,Nat.cast_prod]
  apply prod_congr rfl
  intro p hp
  rw [Nat.cast_sub (pr p hp).pos,Nat.cast_one]

theorem wheel_pos (w : ℕ) : 0 < wheel w :=
  prod_pos fun _ i => (Nat.mem_primesLE.mp i).2.pos

theorem peel (w : ℕ) :
    (∏ p ∈ w.primesLE, eu p) * (↑(wheel w).totient:ℝ) = wheel w := by
  have t : (↑(wheel w).totient : ℝ) = ∏ p ∈ w.primesLE, ((p:ℝ)-1) :=
    tot (fun _ h => (Nat.mem_primesLE.mp h).2)
  rw [t,← prod_mul_distrib,wheel,Nat.cast_prod]
  apply prod_congr rfl
  intro p hp
  have u : (1:ℝ)<p := by exact_mod_cast (Nat.mem_primesLE.mp hp).2.one_lt
  have v : 0 < (p:ℝ)-1 := by linarith
  unfold eu
  field_simp; ring

theorem rough_scale {x w : ℕ} (le : w ≤ x) (lg : 1 ≤ log x) :
    (∏ p ∈ rough w x, eu p) ≤ 20*((wheel w).totient:ℝ)*log x / wheel w := by
  have z : (1:ℝ)<x := by
    contrapose! lg
    exact lt_of_le_of_lt (Real.log_nonpos (by positivity) lg) zero_lt_one
  have wp : (0:ℝ) < wheel w := by exact_mod_cast wheel_pos w
  have lt : 1 < x := by exact_mod_cast z
  have m : (∏ p ∈ x.primesLE, eu p) ≤ 20*log x :=
    (elementary_eu lt).trans (by linarith only [lg])
  have g := mul_le_mul_of_nonneg_right m (Nat.cast_nonneg (α:=ℝ) (wheel w).totient)
  rw [← prod_sdiff (Nat.primesLE_mono le),mul_assoc,peel] at g
  rw [le_div_iff₀ wp]
  exact g.trans_eq (by ring)

theorem compare {x : ℕ} (le : cutoff x ≤ x) (lg : 1 ≤ log x) :
    (∏ p ∈ rough (cutoff x) x, eu p) ≤ 20 * Erase.scale x := by
  unfold Erase.scale
  exact (rough_scale le lg).trans_eq (by dsimp; ring)

theorem positive_scale {x : ℕ} (lg : 1 ≤ log x) : 0 < Erase.scale x := by
  have wp := wheel_pos (cutoff x)
  have tp := Nat.totient_pos.mpr wp
  have a : 0 < log x := zero_lt_one.trans_le lg
  unfold Erase.scale
  dsimp
  positivity

theorem small_scale {x : ℕ} (lg : 1 ≤ log x) : Erase.scale x ≤ log x := by
  have wp := wheel_pos (cutoff x)
  unfold Erase.scale
  dsimp
  rw [div_le_iff₀ (by positivity),mul_comm (log x)]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.totient_le _)) (by linarith)

#print axioms compare

end
end PrimeWindows.Gap.RootBasis
