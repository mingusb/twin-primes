import SharpDensity
import ThinAll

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

theorem cost : ∀ᶠ X : ℕ in atTop, ∀ z : ℝ, 0 ≤ z → z ≤ X →
    Thin.density (Barrier.head z) (Thin.discount X) ≤ Barrier.W z * 3 := by
  filter_upwards [ratio,Drift.scale_limit.eventually (eventually_gt_atTop 0)] with X t l
  intro z p x
  have a : 0 ≤ Thin.discount X := inv_nonneg.mpr l.le
  have w : 0 ≤ Barrier.W z := Barrier.V_pos (fun q m => (Thin.good p q m).1)
  have h : Thin.discount X * (∑ q ∈ Barrier.head z, 1/((q:ℝ)-2)) ≤ log 3 := by
    rw [Thin.discount,inv_mul_le_iff₀ l,mul_comm]
    exact (panel_sum p x).trans t
  have b := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h) w
  rw [Real.exp_log (by norm_num : (0:ℝ)<3)] at b
  refine le_trans ?_ b
  rw [Barrier.W,Barrier.V,Finset.mul_sum,Real.exp_sum,←prod_mul_distrib]
  apply Finset.prod_le_prod
  · intro q m
    obtain ⟨d,hq⟩ := Thin.good p q m
    exact sub_nonneg.mpr ((Thin.unit_le a hq).trans (Cof.g_lt d).le)
  exact fun q m => factor (Thin.good p q m).1

theorem twin_constant : c₂ ≤ 3/4 := by
  rw [←same_constant]
  refine (liuUniversalProduct_le_truncated 3).trans ?_
  norm_num [liuUniversalProductTruncated,Finset.prod_range_succ,liuBaseDeviation,
    Nat.prime_two,Nat.prime_three]

theorem coefficient : Thin.C * Barrier.K ≤ 1.515 := by
  have e : exp (-eulerMascheroniConstant) ≤ 1 := Real.exp_le_one_iff.mpr
    (by linarith only [Real.one_half_lt_eulerMascheroniConstant])
  have c := twin_constant
  have b := mul_le_mul_of_nonneg_left e positive_c₂.le
  rw [Thin.C,jurkatRichertUpperLinearSieveFactor,if_pos (by norm_num : (2:ℝ) ≤ 3),Barrier.K]
  have u : exp eulerMascheroniConstant * exp (-eulerMascheroniConstant) = 1 := by
    rw [←Real.exp_add,add_neg_cancel,Real.exp_zero]
  linarith only [c,b,congrArg (fun x : ℝ => c₂*x) u]

#print axioms cost
#print axioms twin_constant
#print axioms coefficient
end
end GapTwo.Sharp
