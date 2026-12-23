module
public import Quad

@[expose] public section


namespace GapTwo.Quad
open Strip Strip.Triple GapTwo.Left GapTwo.Shared
open Real Finset Filter Classical
noncomputable section

theorem big_min : ∀ᶠ X : ℕ in atTop, ∀ n, pass (cut X) n →
    (Y X:ℝ)^((0.218):ℝ) < n.minFac := by
  filter_upwards [power_gap (C:=(4:ℝ)^(0.218:ℝ))
    (by norm_num : (0.218:ℝ) < 0.801*(3/11)),eventually_ge_atTop 1] with X h x
  intro n g
  have v : (Y X:ℝ) ≤ 4*X := by exact_mod_cast (show Y X ≤ 4*X by unfold Y;omega)
  have u : (X:ℝ) ≤ 2*X := by linarith only [Nat.cast_nonneg (α:=ℝ) X]
  apply lt_of_le_of_lt _ (threshold (r:=0.801) (by norm_num) x g)
  refine (Real.rpow_le_rpow (by positivity) v (by norm_num : (0:ℝ) ≤ 0.218)).trans ?_
  rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 4) (by positivity)]
  exact h.trans (Real.rpow_le_rpow (by positivity) u (by norm_num))


end
end GapTwo.Quad
