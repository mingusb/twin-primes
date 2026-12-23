import ChenLogCertificate

namespace GapTwo.Chen.Poly
open Strip Strip.Survivor Finset Filter Real Classical
open Strip.Triple Strip.Survivor.Ordinary
open scoped Topology
open MathlibNt.SieveTheory.LinearSieve MathlibNt.SieveTheory.SwitchingPrinciple
open AnalyticNumberTheory.Sieve (sieveProductPrimeFactors)
open MathlibNt.SieveTheory.JurkatRichert1965ChenGammaOneQOne
noncomputable section

set_option maxHeartbeats 900000

theorem inner_bound {u : ℝ} (l : 3 ≤ u) (h : u ≤ 4) :
    jurkatRichertInnerIntegral u ≤ I (u-3) := by
  have s : (2:ℝ) ≤ u-1 := by linarith
  have c : ContinuousOn (fun t : ℝ => log (t-1)/t) (Set.Icc 2 (u-1)) := by
    fun_prop (disch := intro t ht; linarith [ht.1])
  have i : ContinuousOn (fun t : ℝ => ID (t-2)) (Set.Icc 2 (u-1)) := by
    unfold ID
    fun_prop
  have d (t : ℝ) (_ : t ∈ Set.uIcc (2:ℝ) (u-1)) :
      HasDerivAt (fun t : ℝ => I (t-2)) (ID (t-2)) t := by
    convert (diff_I (t-2)).comp t ((hasDerivAt_id' t).sub_const 2) using 1 <;> try rfl
    ring
  have j := i.intervalIntegrable_of_Icc s (μ:=MeasureTheory.volume)
  have v := intervalIntegral.integral_mono_on s (c.intervalIntegrable_of_Icc s) j (by
    intro t m
    have e := upper_log (t:=t-2) (by linarith [m.1]) (by linarith [m.2])
    rw [show 1+(t-2)=t-1 by ring,show 2+(t-2)=t by ring,mul_comm] at e
    exact (div_le_iff₀ (by linarith [m.1] : 0 < t)).mpr e)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt d j,show u-1-2=u-3 by ring,
    sub_self,show I 0 = 0 by norm_num [I],sub_zero] at v
  exact v

theorem integrand {u : ℝ} (l : 3 ≤ u) (h : u ≤ 4) :
    10/(u*(5-u))*jurkatRichertInnerIntegral u/4 - jurkatRichertInnerIntegral u/u ≤
      JD (u-3) := by
  have p : 0 < u := by linarith
  have q : 0 < 5-u := by linarith
  have r := mul_le_mul_of_nonneg_left (inner_bound l h)
    (by linarith : 0 ≤ (u-3)+1/2)
  have w := r.trans (bound_JD (by linarith) (by linarith))
  field_simp
  linarith only [w]

#print axioms inner_bound
#print axioms integrand
end
end GapTwo.Chen.Poly
