import ReverseMain

/-! A completely numerical choice of level. The effective exponent
.88 * .56817 = .4999896 lies strictly below the square root. -/
namespace GapTwo.Left
open Strip Strip.Survivor Strip.Survivor.Ordinary Finset Real Filter Classical
noncomputable section

def cut (X : ℕ) := auxSize X (22/25)

theorem high_main : 0.32001 < coefficient 0.56817 / (22/25) := by
  have h := Real.sum_range_le_log_div (by norm_num : (0:ℝ) ≤ 8329/208329)
    (by norm_num) 3
  norm_num [coefficient,Finset.sum_range_succ] at h ⊢
  linarith only [h]

theorem start_bound : ∀ᶠ X : ℕ in atTop,
    0.32001 * forecast X < ((plus X (cut X)).card:ℝ) :=
  prime_lower (by norm_num) (by norm_num) (by norm_num) (by norm_num) high_main

#print axioms high_main
#print axioms start_bound
end
end GapTwo.Left
