module
public import LadderSlow

@[expose] public section


namespace GapTwo.Ladder
open Strip Strip.Survivor Finset Filter Real Classical
open ArithmeticFunction hiding log
open scoped Topology
open MathlibNt.SieveTheory.BombieriVinogradov
open AnalyticNumberTheory.Sieve (unitResidues)
open MathlibNt.SieveTheory.LiuWeight AnalyticNumberTheory.LargeSieve.PanPrincipal
open GapTwo.Mirror hiding hits short
open GapTwo.Screen
open Strip.Survivor.Barrier (K W V)
noncomputable section

variable {X m r : ℕ}

theorem radius (x : 4 ≤ X) (h :
    |((rough X (size m)).card:ℝ) - fee X (size m)| ≤
      forecast X + fee X (size m) * price r) :
    |(Soft.twins X).card / forecast X - response X m -
      fee X (size m) / ((slots m:ℝ)*forecast X)| ≤
        (slots m:ℝ)⁻¹ + fee X (size m) / ((slots m:ℝ)*forecast X) * price r := by
  have f := Moving.positive (by omega : 1 < X)
  have i : 0 < (slots m:ℝ) := by unfold slots;positivity
  have z : (Soft.twins X).card / forecast X - response X m =
      (rough X (size m)).card / ((slots m:ℝ)*forecast X) := by
    rw [identity x,population,div_div,slots,size,mul_comm (forecast X)]
  rw [z,←sub_div,abs_div,abs_of_pos (mul_pos i f)]
  exact (div_le_div_of_nonneg_right h (mul_pos i f).le).trans_eq (by field_simp)

theorem slow {m : ℕ → ℕ} (d : Tendsto m atTop atTop)
    (a : ∀ᶠ X : ℕ in atTop, size (m X) ≤ 2*station X) :
    Tendsto (fun X => (Soft.twins X).card / forecast X - response X (m X))
      atTop (𝓝 (exp (-eulerMascheroniConstant))) := by
  have g := fee_limit d a
  have u := (slots_grow d).inv_tendsto_atTop.add (g.mul (free.comp (rows_grow d)))
  rw [mul_zero,zero_add] at u
  have y : Tendsto (fun X => (Soft.twins X).card / forecast X - response X (m X) -
      fee X (size (m X)) / ((slots (m X):ℝ)*forecast X)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ u
    filter_upwards [counted (by norm_num : (0:ℝ)<1),eventually_ge_atTop 4,
      (rows_grow d).eventually (eventually_ge_atTop 2)] with X c x p
    rw [Real.norm_eq_abs]
    have j : 25*(capRow (m X)+1) ≤ 6*size (m X) := by unfold capRow at p ⊢;omega
    apply radius x
    simpa only [one_mul] using c _ _ (by unfold size;omega) p j
  simpa only [sub_add_cancel,zero_add] using y.add g



end
end GapTwo.Ladder
