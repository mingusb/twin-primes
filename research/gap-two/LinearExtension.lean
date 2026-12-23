import LinearThree

namespace GapTwo.Linear
open Strip Strip.Survivor Finset Filter Real Classical
open ArithmeticFunction hiding log
open scoped Topology
open MathlibNt.SieveTheory.BombieriVinogradov
open AnalyticNumberTheory.Sieve (unitResidues)
open MathlibNt.SieveTheory.LiuWeight AnalyticNumberTheory.LargeSieve.PanPrincipal
open GapTwo.Mirror hiding hits short
open GapTwo.Screen
open Strip.Survivor.Barrier (K W V)
open GapTwo.Ladder Strip.Survivor.Ordinary
open Strip.Triple (Y yp yl y_top)
open MathlibNt.SieveTheory.LinearSieve MathlibNt.SieveTheory.SwitchingPrinciple
open AnalyticNumberTheory.Sieve (sieveProductPrimeFactors)
open MathlibNt.SieveTheory.JurkatRichert1965ChenGammaOneQOne
noncomputable section

variable {m k : ℕ} {u : ℝ}
local notation "E" => exp (-eulerMascheroniConstant)

theorem flow (s : 4 ≤ u) : 4 * jr1965f 4 + (u-4) ≤ u * jr1965f u := by
  have w : ContinuousOn (fun t : ℝ => jr1965F (t-1)) (Set.Icc 4 u) :=
    continuousOn_jr1965F.comp (continuousOn_id.sub continuousOn_const)
      (fun x i => by change 0 < x-1; linarith only [i.1])
  have y := intervalIntegral.integral_mono_on (μ:=MeasureTheory.volume)
    s (intervalIntegrable_const (c:=(1:ℝ))) (w.intervalIntegrable_of_Icc s)
    (fun x i => one_le_jr1965F (by linarith only [i.1] : 1 ≤ x-1))
  rw [jr1965f_integral_recurrence (by norm_num : (2:ℝ) ≤ 4) s]
  simpa only [intervalIntegral.integral_const,smul_eq_mul,mul_one] using
    add_le_add_right y (4 * jr1965f 4)

theorem credit8 (h : 8 ≤ k) : 4 * log 3 + E*((k:ℝ)-8) ≤ credit k (1/2) := by
  have v := flow (show 4 ≤ (1/2:ℝ)*k by linarith only [show (8:ℝ) ≤ k by exact_mod_cast h])
  have j := stated (by decide : 5 ≤ 8) le_rfl
  norm_num [credit] at j
  unfold credit
  linarith only [j,mul_le_mul_of_nonneg_left v (exp_pos (-eulerMascheroniConstant)).le]

def anchor (m : ℕ) : ℝ :=
  if m = 2 then 2.77258872 else 4.39444915 + 0.5614*((size m:ℝ)-8)

theorem anchor_lt (p : 2 ≤ m) : anchor m < credit (size m) (1/2) := by
  by_cases l : m = 2
  · subst m
    rw [stated (by decide) (by decide)]
    norm_num [anchor,size]
    linarith only [Real.log_two_gt_d9]
  have d : 8 ≤ size m := by unfold size;omega
  refine lt_of_lt_of_le ?_ (credit8 d)
  rw [anchor,if_neg l]
  have f : 0 ≤ (size m:ℝ) - 8 := sub_nonneg.mpr (by exact_mod_cast d)
  linarith only [Real.log_three_gt_d9,mul_le_mul_of_nonneg_right Screen.value_floor.le f]

theorem anchor_test (p : 2 ≤ m) : ∀ᶠ X : ℕ in atTop, ∀ s : ℝ, s ≤ response X m →
    (s + anchor m/(slots m:ℝ))*forecast X < (Soft.twins X).card := by
  have v : 0 < (slots m:ℝ) := by unfold slots;positivity
  have j : anchor m / (slots m:ℝ) * ((2*m+1:ℕ):ℝ) < credit (2*m+2) (1/2) := by
    change anchor m / (slots m:ℝ) * (slots m:ℝ) < _
    rw [div_mul_cancel₀ _ v.ne']
    exact anchor_lt p
  filter_upwards [floor_at p j,eventually_gt_atTop 1] with X w x s h
  rw [←lt_div_iff₀ (Moving.positive x)]
  linarith only [w,h]

#print axioms flow
#print axioms credit8
#print axioms anchor_lt
#print axioms anchor_test
end
end GapTwo.Linear
