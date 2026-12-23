import MarkedCover

/-! An explicit leading coefficient for each fixed factor count.
The threshold in X here may depend on j. For a single threshold
working simultaneously for every j use Tilt.all. -/
namespace GapTwo.Ford
open Strip Filter Finset Real Classical
noncomputable section

theorem fixed (j : ℕ) : ∀ᶠ X : ℕ in atTop,
    ((Tail.few X (j+1)).card:ℝ) ≤ 5.6 / j.factorial * Sharp.size X * Drift.scale X^j := by
  filter_upwards [subtotal j,scarce j,eventually_gt_atTop 1] with X b e x
  have h := mul_le_mul_of_nonneg_left (count x j) (Nat.cast_nonneg (α:=ℝ) j.factorial)
  have t : 0 < (j.factorial:ℝ) := by positivity
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,le_div_iff₀ t]
  linarith only [h,e,b]

theorem six : ∀ᶠ X : ℕ in atTop,
    ((Tail.few X 6).card:ℝ) ≤ 7/150 * Sharp.size X * (Drift.scale X)^5 := by
  have a := fixed 5
  norm_num [Nat.factorial] at a ⊢
  exact a

#print axioms fixed
#print axioms six
end
end GapTwo.Ford
