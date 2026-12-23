import ChenDelay

namespace GapTwo.Chen
open Strip Strip.Survivor Finset Filter Real Classical
open Strip.Triple Strip.Survivor.Ordinary
open scoped Topology
open MathlibNt.SieveTheory.LinearSieve MathlibNt.SieveTheory.SwitchingPrinciple
open AnalyticNumberTheory.Sieve (sieveProductPrimeFactors)
open MathlibNt.SieveTheory.JurkatRichert1965ChenGammaOneQOne
noncomputable section

local notation "G" => (2 * exp eulerMascheroniConstant)
local notation "J" => jurkatRichertJ

theorem inner_half {u : ℝ} (h : 3 ≤ u) (k : u ≤ 4) :
    jurkatRichertInnerIntegral u ≤ 1/2 := by
  have s : (2:ℝ) ≤ u-1 := by linarith
  have c : ContinuousOn (fun t : ℝ => log (t-1)/t) (Set.Icc 2 (u-1)) := by
    fun_prop (disch := intro t ht; linarith [ht.1])
  have f := intervalIntegral.integral_mono_on (μ:=MeasureTheory.volume) s (c.intervalIntegrable_of_Icc s)
    (intervalIntegrable_const (c := (1/2:ℝ))) (fun x m => by
      rw [div_le_iff₀ (by linarith [m.1] : 0 < x)]
      linarith [m.2,Real.log_le_sub_one_of_pos (by linarith [m.1] : 0 < x-1)])
  rw [intervalIntegral.integral_const,smul_eq_mul] at f
  unfold jurkatRichertInnerIntegral
  linarith

theorem j_sixth : J ≤ 1/6 := by
  have s : (3:ℝ) ≤ 4 := by norm_num
  have c : ContinuousOn (fun t : ℝ => jurkatRichertInnerIntegral t/t) (Set.Icc 3 4) :=
    (continuousOn_jurkatRichertInnerIntegral_three_five.mono (Set.Icc_subset_Icc le_rfl (by norm_num : (4:ℝ)≤5))).div continuousOn_id (fun t m => by
      change t ≠ 0; linarith [m.1])
  have f := intervalIntegral.integral_mono_on (μ:=MeasureTheory.volume) s (c.intervalIntegrable_of_Icc s)
    (intervalIntegrable_const (c := (1/6:ℝ))) (fun x m => by
      rw [div_le_iff₀ (by linarith [m.1] : 0 < x)]
      linarith [m.1,inner_half m.1 m.2])
  rw [intervalIntegral.integral_const,smul_eq_mul] at f
  unfold jurkatRichertJ
  linarith

theorem at_five : 5 * jr1965f 5 = G * (log 4 + J) := by
  have r := jr1965f_integral_recurrence (v:=4) (by norm_num) (by norm_num : (4:ℝ) ≤ 5)
  rw [intervalIntegral.integral_comp_sub_right jr1965F,
    show (4:ℝ)-1=3 by norm_num,show (5:ℝ)-1=4 by norm_num,first_interval (by norm_num)
    le_rfl,show (4:ℝ)-1=3 by norm_num] at r
  have s : (3:ℝ) ≤ 4 := by norm_num
  have v : (∫ t in (3:ℝ)..4, jr1965F t) =
      G * ((log 4 - log 3) + J) := by
    have a : ContinuousOn (fun t : ℝ => 1/t) (Set.Icc 3 4) := by
      fun_prop (disch := intro t ht; linarith [ht.1])
    have b : ContinuousOn (fun t : ℝ => jurkatRichertInnerIntegral t/t) (Set.Icc 3 4) :=
      (continuousOn_jurkatRichertInnerIntegral_three_five.mono (Set.Icc_subset_Icc le_rfl (by norm_num : (4:ℝ)≤5))).div continuousOn_id (fun t m => by
        change t ≠ 0; linarith [m.1])
    have d (t : ℝ) (m : t ∈ Set.uIcc (3:ℝ) 4) : HasDerivAt log (1/t) t := by
      rw [Set.uIcc_of_le s] at m
      simpa [one_div] using Real.hasDerivAt_log (by linarith [m.1] : t ≠ 0)
    rw [←intervalIntegral.integral_eq_sub_of_hasDerivAt d (a.intervalIntegrable_of_Icc s),
      jurkatRichertJ,←intervalIntegral.integral_add (a.intervalIntegrable_of_Icc s)
        (b.intervalIntegrable_of_Icc s),←intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro t m
    rw [Set.uIcc_of_le s] at m
    have e : 0 < t := by linarith [m.1]
    dsimp only
    rw [←add_div,←mul_div_assoc,eq_div_iff e.ne',mul_comm]
    exact upper_identity m.1 m.2
  linarith only [r,v]

#print axioms inner_half
#print axioms j_sixth
#print axioms at_five
end
end GapTwo.Chen
