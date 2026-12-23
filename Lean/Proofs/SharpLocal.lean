module
public import SharpDensity
public import ThinAll

@[expose] public section


namespace GapTwo.Sharp
open Strip Strip.Survivor Strip.Survivor.Ordinary Filter Finset Real Classical
open MathlibNt.SieveTheory.SingularSeries
open MathlibNt.SieveTheory.SwitchingPrinciple
noncomputable section

theorem factor {q : ℕ} {r : ℝ} (h : 3 ≤ q) :
    1 - Thin.unit r q ≤ (1-Barrier.g q)*exp (r*(1/((q:ℝ)-2))) := by
  have t : (3:ℝ) ≤ q := by exact_mod_cast h
  have v := sub_nonneg.mpr (Cof.g_lt h).le
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) v)
  have d : (0:ℝ) < q - 1 := by linarith
  have i : (0:ℝ) < q - 2 := by linarith
  unfold Thin.unit Barrier.g
  field_simp
  linarith only




end
end GapTwo.Sharp
