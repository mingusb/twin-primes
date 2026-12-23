import ChenCurve

namespace GapTwo.Chen.Poly
open Strip Strip.Survivor Finset Filter Real Classical
open Strip.Triple Strip.Survivor.Ordinary
open scoped Topology
open MathlibNt.SieveTheory.LinearSieve MathlibNt.SieveTheory.SwitchingPrinciple
open AnalyticNumberTheory.Sieve (sieveProductPrimeFactors)
open MathlibNt.SieveTheory.JurkatRichert1965ChenGammaOneQOne
noncomputable section

set_option maxHeartbeats 900000

def majorant (t : ℝ) := P (1-3*t) / (1-t)
def antiderivative (t : ℝ) := A*log t - B*log (1-t) + R t

theorem continuous : ContinuousOn majorant (Set.Icc 0.1 H) := by
  unfold majorant P H
  fun_prop (disch := intro x m; linarith [m.2])

theorem diff_area {t : ℝ} (m : t ∈ Set.Icc 0.1 H) :
    HasDerivAt antiderivative (majorant t/t) t := by
  obtain ⟨a,b⟩ := m
  unfold H at b
  have p : 0 < t := by linarith
  have q : 0 < 1-t := by linarith
  have f := (Real.hasDerivAt_log p.ne').const_mul A
  have g := ((Real.hasDerivAt_log q.ne').comp t ((hasDerivAt_id' t).const_sub 1)).const_mul B
  convert (f.sub g).add (diff_R t) using 1 <;> try rfl
  rw [majorant,partials]
  field_simp
  ring

theorem outer_integral :
    (∫ t in (0.1:ℝ)..H, majorant t/t) < 0.49101 := by
  have s : (0.1:ℝ) ≤ H := by norm_num [H]
  have c : ContinuousOn (fun t => majorant t/t) (Set.Icc 0.1 H) :=
    continuous.div continuousOn_id (fun t m => by change t ≠ 0; linarith [m.1])
  have d (t : ℝ) (m : t ∈ Set.uIcc 0.1 H) :
      HasDerivAt antiderivative (majorant t/t) t :=
    diff_area (by rwa [Set.uIcc_of_le s] at m)
  have a : log (H/0.1) < 1.203973 := by
    apply (Real.log_lt_iff_lt_exp (by norm_num [H])).mpr
    apply lt_of_lt_of_le _ (Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 1.203973) 12)
    norm_num [H,sum_range_succ,Nat.factorial]
  have b : 0.30010459 < log ((1-0.1)/(1-H)) := by
    have k := Real.sum_range_le_log_div (by norm_num : (0:ℝ) ≤ 7/47) (by norm_num) 6
    norm_num [H,sum_range_succ] at k ⊢
    linarith only [k]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt d (c.intervalIntegrable_of_Icc s)]
  rw [Real.log_div (by norm_num [H]) (by norm_num)] at a
  rw [Real.log_div (by norm_num) (by norm_num [H])] at b
  unfold antiderivative A B R
  unfold H at a b ⊢
  linarith only [a,b]

#print axioms diff_area
#print axioms outer_integral
end
end GapTwo.Chen.Poly
