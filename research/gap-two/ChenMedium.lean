import ChenUpper
import ChenDifferenceCertificate

namespace GapTwo.Chen
open Strip Strip.Survivor Finset Filter Real Classical
open Strip.Triple Strip.Survivor.Ordinary
open scoped Topology
open MathlibNt.SieveTheory.LinearSieve MathlibNt.SieveTheory.SwitchingPrinciple
open AnalyticNumberTheory.Sieve (sieveProductPrimeFactors)
open MathlibNt.SieveTheory.JurkatRichert1965ChenGammaOneQOne
open MathlibNt.SieveTheory.MertensTheorem
noncomputable section

def mediumPrice := 4.00072 * (log 8 + jurkatRichertK/2) + 0.000001

theorem medium_area : ∀ᶠ X : ℕ in atTop,
    1.00018 * multiplier * (∑ q ∈ medium X, charge X q) ≤ mediumPrice := by
  have c : ContinuousOn profile (Set.Icc 0.1 H) := by
    rw [show (0.1:ℝ)=1/10 by norm_num]
    exact jurkatRichertUpperLinearSieveFactor_zeroEpsilon_continuousOn
  have t := ((tendsto_weightedPrimeReciprocalLogSum (by norm_num)
    (by norm_num [H]) c).comp y_top).const_mul (1.00018 * multiplier)
  have d : 1.00018 * multiplier * (∫ t in (0.1:ℝ)..H, profile t / t) < mediumPrice := by
    unfold profile H
    rw [show (0.1:ℝ)=1/10 by norm_num,jurkatRichertUpperLinearSieveFactor_zeroEpsilon_integral,
      mediumPrice,multiplier,Real.exp_neg]
    field_simp
    linarith
  filter_upwards [t.eventually (gt_mem_nhds d)] with X h
  exact h.le

theorem saved : 2*basePrice - mediumPrice ≥ 2.65072 := by
  unfold basePrice mediumPrice
  rw [show (4:ℝ)=2^2 by norm_num,show (8:ℝ)=2^3 by norm_num,Real.log_pow,Real.log_pow]
  push_cast
  linarith only [Real.log_two_gt_d9,j_sixth,Poly.saved]

theorem bill_medium :
    ∀ᶠ X : ℕ in atTop, ∀ Q : ℕ, 0 < Q → Odd Q → small Q X →
      (∑ q ∈ medium X, ((hits X Q q).card:ℝ)) ≤
        mediumPrice * forecast X * price Q + ∑ q ∈ medium X, bill X (Q*q) := by
  filter_upwards [unit_bill,medium_area,eventually_gt_atTop 1] with X a b x
  intro Q u o v
  have e : 0 ≤ price Q := (by positivity : (0:ℝ) ≤ 1 / Q).trans
    (price_ge ((good X 0.1).sub (inside (by norm_num) (by omega) o v)) u)
  refine (sum_le_sum (s:=medium X) (fun q m => a q m Q u o v)).trans ?_
  rw [sum_add_distrib,←Finset.mul_sum]
  apply add_le_add_left
  linarith only [mul_le_mul_of_nonneg_right b (mul_nonneg (Moving.positive x).le e)]

#print axioms medium_area
#print axioms saved
#print axioms bill_medium
end
end GapTwo.Chen
