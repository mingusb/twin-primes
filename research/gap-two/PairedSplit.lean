import PairedSelect

namespace GapTwo.Paired
open Strip Strip.Survivor Finset Filter Real Classical
open GapTwo.Chen hiding charge
open GapTwo.Lift hiding charge
open GapTwo.Moments
open GapTwo.Profile
open ArithmeticFunction hiding log
open scoped Topology
noncomputable section

/-- One unit for a degree pair in the comparison model. -/
def unitAt (m X : ℕ) := Drift.scale X^m * forecast X / m.factorial

theorem target_units (m X : ℕ) : target X m = 0.34325 * unitAt m X := by
  rw [Profile.target,unitAt]
  ring

theorem large_unit (m : ℕ) : ∀ᶠ X : ℕ in atTop, Drift.scale X ≤ unitAt m X := by
  filter_upwards [long.eventually (eventually_ge_atTop (m.factorial:ℝ)),
    Drift.scale_limit.eventually (eventually_ge_atTop 1), eventually_gt_atTop 1] with X h u x
  have p : 0 < Drift.scale X := lt_of_lt_of_le zero_lt_one u
  have w := Moving.positive x
  rw [resolution,le_div_iff₀ p] at h
  rw [unitAt, le_div_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos m)),mul_comm]
  exact h.trans (le_mul_of_one_le_left w.le (one_le_pow₀ u))

/-- The O(1/L) loss in the first part will pay for all the higher
degrees in the difference. -/
def portion (m X : ℕ) (z C : ℝ) :=
  ⌊(z-C/Drift.scale X) * unitAt m X⌋₊

theorem portion_le (m : ℕ) {z C : ℝ} (p : 0 < z) :
    ∀ᶠ X : ℕ in atTop, (portion m X z C : ℝ) ≤ (z-C/Drift.scale X)*unitAt m X := by
  filter_upwards [large_unit m,Drift.scale_limit.eventually (eventually_ge_atTop (C/z)),
    Drift.scale_limit.eventually (eventually_gt_atTop 0)] with X h q t
  have b : C / Drift.scale X ≤ z := (div_le_iff₀ t).mpr (by
    rw [div_le_iff₀ p,mul_comm] at q; exact q)
  exact Nat.floor_le (mul_nonneg (sub_nonneg.mpr b) (t.le.trans h))

theorem portion_ge (m : ℕ) {z y C : ℝ} (p : y < z) :
    ∀ᶠ X : ℕ in atTop, y * unitAt m X ≤ (portion m X z C:ℝ) := by
  filter_upwards [large_unit m,Drift.scale_limit.eventually (eventually_ge_atTop ((C+1)/(z-y))),
    Drift.scale_limit.eventually (eventually_gt_atTop 0)] with X h q t
  have b : 1/Drift.scale X ≤ z-C/Drift.scale X-y := by
    rw [div_le_iff₀ (sub_pos.mpr p)] at q
    rw [le_sub_iff_add_le,add_comm,le_sub_iff_add_le,add_assoc,←add_div,←le_sub_iff_add_le']
    rw [div_le_iff₀ t]; linarith
  have e := (one_le_div t).mpr h
  rw [div_eq_inv_mul, ←one_div] at e
  have g := e.trans (mul_le_mul_of_nonneg_right b (t.le.trans h))
  have f := Nat.lt_floor_add_one ((z-C/Drift.scale X)*unitAt m X)
  rw [portion]
  linarith only [g,f]

theorem remaining (m X : ℕ) {z : ℝ} (u : z ≤ 0.34325) (v : 0 ≤ unitAt m X) :
    (portion m X (0.34325-z) 0:ℝ) ≤ (0.34325-z)*unitAt m X := by
  rw [portion,zero_div,sub_zero]
  exact Nat.floor_le (mul_nonneg (sub_nonneg.mpr u) v)

#print axioms target_units
#print axioms large_unit
#print axioms portion_le
#print axioms portion_ge
#print axioms remaining
end
end GapTwo.Paired
