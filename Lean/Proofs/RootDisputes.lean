module
public import RootCatalog

@[expose] public section


namespace PrimeWindows.Gap.RootBasis
open Finset Localize Progression Erase Form TrialBounds Filter
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 6500


def err (w : ℕ) : ℝ := (1+1/(w:ℝ))^3675-1

theorem err_nonnegative (w : ℕ) : 0 ≤ err w := by
  unfold err
  exact sub_nonneg.mpr (one_le_pow₀ (le_add_of_nonneg_right (by positivity)))

theorem err_vanish : Tendsto (fun x => err (cutoff x)) atTop (nhds 0) := by
  have r : Tendsto (fun x => (1:ℝ)/cutoff x) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp grows)
  have j := ((tendsto_const_nhds (x:=(1:ℝ))).add r).pow 3675
  simpa only [err,add_zero,one_pow,sub_self] using j.sub_const 1

theorem cleanBound {H : Finset ℕ} (c : H.card = 34) {x : ℕ}
    (le : cutoff x ≤ x) (lg : 1 ≤ Real.log x) :
    (∏ p ∈ rough (cutoff x) x, cleanTotal H p) ≤
    (20*Erase.scale x)^34 := by
  refine (less (fun _ _ => sum_nonneg fun _ _ => clean_nonneg _ _)
    (fun p i => (bound_clean H (ends_rough i).2.2).2)).trans ?_
  rw [c,prod_pow]
  exact pow_le_pow_left₀ (prod_nonneg fun p i =>
    zero_le_one.trans (weight1 (ends_rough i).2.2)) (compare le lg) _

theorem disputes {H R : Finset ℕ} (c : H.card = 34) {x : ℕ}
    (u : 0 < cutoff x) (le : cutoff x ≤ x) (lg : 1 ≤ Real.log x)
    {F : ℕ → ℕ → Site H} (v : Visible (rough (cutoff x) x) R F) :
    (∑ i ∈ R, ∑ j ∈ R, diffMass (rough (cutoff x) x) F i j) ≤
      (20*Erase.scale x)^34*err (cutoff x) := by
  let P := rough (cutoff x) x
  have t : (∏ p ∈ P, gross H p) ≤ (∏ p ∈ P, cleanTotal H p) *
      (1 + (1:ℝ)/cutoff x)^3675 := by
    refine (less (fun _ _ => sum_nonneg fun _ _ => abs_nonneg _)
      (fun p i => bound_gross H c (ends_rough i).2.2)).trans ?_
    rw [prod_mul_distrib,prod_pow]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (prod_nonneg (fun p i =>
        zero_le_one.trans (stars _ (ends_rough i).2.2.two_le))) (sparse u le) _)
      (prod_nonneg fun _ _ => sum_nonneg fun _ _ => clean_nonneg _ _)
  refine (diffBound v).trans ((sub_le_sub t (le_refl (∏ p ∈ P, cleanTotal H p))).trans ?_)
  rw [← mul_sub_one]
  exact mul_le_mul_of_nonneg_right (cleanBound c le lg) (err_nonnegative _)
#print axioms disputes
#print axioms err_vanish

end
end PrimeWindows.Gap.RootBasis
