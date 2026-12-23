module
public import ChenInnerCertificate

@[expose] public section


namespace GapTwo.Chen.Poly
open Strip Strip.Survivor Finset Filter Real Classical
open Strip.Triple Strip.Survivor.Ordinary
open scoped Topology
open MathlibNt.SieveTheory.LinearSieve MathlibNt.SieveTheory.SwitchingPrinciple
open AnalyticNumberTheory.Sieve (sieveProductPrimeFactors)
open MathlibNt.SieveTheory.JurkatRichert1965ChenGammaOneQOne
noncomputable section

set_option maxHeartbeats 900000

/-- A rational certificate for the particular *difference* used by the sieve. -/
theorem saved : (-0.014888 : ℝ) ≤ jurkatRichertJ - jurkatRichertK / 4 := by
  have s : (3:ℝ) ≤ 4 := by norm_num
  have q := continuousOn_jurkatRichertInnerIntegral_three_five.mono
    (Set.Icc_subset_Icc le_rfl (by norm_num : (4:ℝ) ≤ 5))
  have h : ContinuousOn (fun t : ℝ => jurkatRichertInnerIntegral t/t) (Set.Icc 3 4) :=
    q.div continuousOn_id (fun t m => by change t ≠ 0; linarith [m.1])
  have g : ContinuousOn (fun t : ℝ => 10/(t*(5-t))*jurkatRichertInnerIntegral t/4)
      (Set.Icc 3 4) := by
    apply ContinuousOn.div_const
    apply ContinuousOn.mul _ q
    fun_prop (disch := intro t m; exact mul_ne_zero (by linarith [m.1]) (by linarith [m.2]))
  have j : ContinuousOn (fun t : ℝ => JD (t-3)) (Set.Icc 3 4) := by
    unfold JD
    fun_prop
  have d (t : ℝ) (_ : t ∈ Set.uIcc (3:ℝ) 4) :
      HasDerivAt (fun t : ℝ => J (t-3)) (JD (t-3)) t := by
    convert (diff_J (t-3)).comp t ((hasDerivAt_id' t).sub_const 3) using 1 <;> try rfl
    ring
  have i := j.intervalIntegrable_of_Icc s (μ:=MeasureTheory.volume)
  have l := g.intervalIntegrable_of_Icc s (μ:=MeasureTheory.volume)
  have r := h.intervalIntegrable_of_Icc s (μ:=MeasureTheory.volume)
  have v := intervalIntegral.integral_mono_on s (l.sub r) i (fun _ m => integrand m.1 m.2)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt d i,intervalIntegral.integral_sub l r,
    intervalIntegral.integral_div] at v
  have e : J (4-3) - J (3-3) ≤ 0.014888 := by norm_num [J]
  unfold jurkatRichertJ jurkatRichertK
  linarith only [v,e]


end
end GapTwo.Chen.Poly
