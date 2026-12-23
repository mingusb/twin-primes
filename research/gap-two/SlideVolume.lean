import SlideRoom

namespace GapTwo.Slide
open Strip Strip.Survivor Finset Filter Real Classical
open ArithmeticFunction hiding log
open scoped Topology
open Strip.Survivor.Ordinary
open Strip.Triple (Y yp yl y_top)
open Wu2004MeanValue MathlibNt.SieveTheory.LinearSieve
open GapTwo.Screen
open GapTwo.Linear (rad baseSet kept)
open Strip.Triple (atLog)
open GapTwo.Quartic
noncomputable section

/-- The cutoff may be chosen separately at each X. -/
structure Motion (a : ℕ → ℝ) : Prop where
  small : ∀ᶠ X : ℕ in atTop, 0 < a X ∧ a X ≤ 1
  wide : Tendsto (fun X : ℕ => a X^3 * log X) atTop atTop

variable {a : ℕ → ℝ}

theorem wide_one (m : Motion a) : Tendsto (fun X : ℕ => a X * log X) atTop atTop := by
  refine tendsto_atTop_mono' atTop ?_ m.wide
  filter_upwards [m.small,eventually_gt_atTop 1] with X y x
  exact mul_le_mul_of_nonneg_right
    (pow_le_of_le_one y.1.le y.2 (by decide : (3:ℕ) ≠ 0))
    (Real.log_pos (Nat.one_lt_cast.mpr x)).le

theorem volume (m : Motion a) :
    ∀ᶠ X : ℕ in atTop, ∑ n ∈ regionRows (a X) X, 1/(n:ℝ) ≤ 0.02777812*(a X)^3 := by
  obtain ⟨C,_,g⟩ := mass_uniform
  filter_upwards [m.small,(wide_one m).eventually (eventually_ge_atTop (max C 6000000)),
    eventually_gt_atTop 1] with X t b u
  have y := Real.log_le_log (Nat.cast_pos.mpr (show 0 < X by omega))
    (Nat.cast_le.mpr (show X ≤ Y X by unfold Y;omega))
  have k : max C 6000000 ≤ a X*log (Y X) := b.trans (mul_le_mul_of_nonneg_left y t.1.le)
  obtain ⟨U,l,i,j⟩ := fit t.1 t.2 (le_trans (le_max_right _ _) k)
  exact (volume_le t.1 t.2 i j).trans
    (g _ t.1 t.2 U ((le_trans (le_max_left _ _) k).trans (mul_le_mul_of_nonneg_left l t.1.le)))

theorem few_duplicates (m : Motion a) :
    ∀ᶠ X : ℕ in atTop, ((dup X).card:ℝ) ≤ 0.000000001*a X^3*forecast X := by
  filter_upwards [dup_decay 1 (by norm_num : (0:ℝ)<0.000000001),
    m.wide.eventually (eventually_ge_atTop 1),eventually_gt_atTop 1] with X b y x
  rw [pow_one] at b
  rw [←mul_le_mul_iff_right₀ (Real.log_pos (Nat.one_lt_cast.mpr x : (1:ℝ)<X))]
  linarith only [b,mul_le_mul_of_nonneg_right y (Moving.positive x).le]

#print axioms wide_one
#print axioms volume
#print axioms few_duplicates
end
end GapTwo.Slide
