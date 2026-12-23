import ChenScale

namespace GapTwo.Chen
open Strip Strip.Survivor Finset Filter Real Classical
open Strip.Triple Strip.Survivor.Ordinary
open scoped Topology
open MathlibNt.SieveTheory.LinearSieve MathlibNt.SieveTheory.SwitchingPrinciple
open AnalyticNumberTheory.Sieve (sieveProductPrimeFactors)
open MathlibNt.SieveTheory.JurkatRichert1965ChenGammaOneQOne
noncomputable section

local notation "G" => (2 * exp eulerMascheroniConstant)

theorem upper_identity {u : ℝ} (h : 3 ≤ u) (k : u ≤ 4) :
    u * jr1965F u = G * (1 + jurkatRichertInnerIntegral u) := by
  have r := jr1965F_integral_recurrence (v:=3) (by norm_num) h
  rw [jr1965F_eq_of_le_three le_rfl] at r
  have t : (∫ x in (3:ℝ)..u, jr1965f (x-1)) =
      G * jurkatRichertInnerIntegral u := by
    rw [intervalIntegral.integral_comp_sub_right jr1965f,
      show (3:ℝ)-1=2 by norm_num,jurkatRichertInnerIntegral,←intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro x w
    rw [Set.uIcc_of_le (by linarith : (2:ℝ) ≤ u-1)] at w
    rw [first_interval w.1 (by linarith [w.2])]
    ring
  rw [t] at r
  linarith only [r]

theorem upper_delay {u : ℝ} (h : 0 < u) (k : u ≤ 4) :
    jurkatRichertUpperLinearSieveFactor u = jr1965F u := by
  unfold jurkatRichertUpperLinearSieveFactor
  split_ifs with hu
  · rw [jr1965F_eq_of_le_three hu]
  rw [div_mul_eq_mul_div,div_eq_iff h.ne',mul_comm (jr1965F u)]
  exact (upper_identity (le_of_not_ge hu) k).symm

theorem upper_price {u v : ℝ} (h : 0 < u) (hu : u ≤ v) (hv : v ≤ 4) :
    u * jr1965F u ≤ v * jr1965F v := by
  by_cases t : v ≤ 3
  · have q : 0 < v := h.trans_le hu
    rw [jr1965F_eq_of_le_three (hu.trans t),jr1965F_eq_of_le_three t]
    field_simp
    exact le_rfl
  by_cases s : u ≤ 3
  · rw [jr1965F_eq_of_le_three s,upper_identity (le_of_not_ge t) hv,
      mul_div_cancel₀ _ h.ne']
    exact le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_right
      (jurkatRichertInnerIntegral_nonneg (le_of_not_ge t)))
  rw [jr1965F_integral_recurrence (v:=u) (by linarith) hu]
  exact le_add_of_nonneg_right (intervalIntegral.integral_nonneg hu fun x hx =>
    jr1965f_nonneg (by linarith [hx.1]))

#print axioms upper_identity
#print axioms upper_delay
#print axioms upper_price
end
end GapTwo.Chen
