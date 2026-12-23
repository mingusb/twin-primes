module
public import MarginTest

@[expose] public section


/-! Compare the true ratio at the specified two arguments with larger moments
on exactly the same set of prime starts, without a multiplicity cutoff. -/
namespace GapTwo.Moments
open Strip Filter Finset Real Classical
open ArithmeticFunction hiding log
noncomputable section




theorem rate_small : ∀ᶠ X : ℕ in atTop, 0 < ratioRate X ∧ ratioRate X ≤ 1 := by
  filter_upwards [Drift.scale_limit.eventually (eventually_gt_atTop 1)] with X l
  have p : 0 < 2 * Drift.scale X := by linarith
  exact ⟨one_div_pos.mpr p, (div_le_one p).mpr (by linarith)⟩



end
end GapTwo.Moments
