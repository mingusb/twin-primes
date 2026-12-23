import ChenDelayIntegral

namespace GapTwo.Chen
open Strip Strip.Survivor Finset Filter Real Classical
open Strip.Triple Strip.Survivor.Ordinary
open scoped Topology
open MathlibNt.SieveTheory.LinearSieve MathlibNt.SieveTheory.SwitchingPrinciple
open AnalyticNumberTheory.Sieve (sieveProductPrimeFactors)
open MathlibNt.SieveTheory.JurkatRichert1965ChenGammaOneQOne
noncomputable section

local notation "G" => (2 * exp eulerMascheroniConstant)

def basePrice := 4 * (log 4 + jurkatRichertJ - 0.000125)

theorem near_five :
    G * (log 4 + jurkatRichertJ - 0.000125) ≤ 4.99975 * jr1965f 4.99975 := by
  have l : (4.99975:ℝ) ≤ 5 := by norm_num
  have z : (0:ℝ) < G := by positivity
  have c : ContinuousOn (fun t => jr1965F (t-1)) (Set.Icc (4.99975:ℝ) 5) :=
    continuousOn_jr1965F.comp (continuousOn_id.sub continuousOn_const)
      (by intro t h; change 0 < t-1; linarith [h.1])
  have g (t : ℝ) (m : t ∈ Set.Icc (4.99975:ℝ) 5) : jr1965F (t-1) ≤ G/2 := by
    have a : 3 ≤ t-1 := by linarith [m.1]
    have b : t-1 ≤ 4 := by linarith [m.2]
    have p := jr1965F_pos (by linarith : 0 < t-1)
    nlinarith only [upper_identity a b, mul_le_mul_of_nonneg_left (inner_half a b) z.le,
      mul_le_mul_of_nonneg_right a p.le]
  have h := intervalIntegral.integral_mono_on (μ:=MeasureTheory.volume) l
    (c.intervalIntegrable_of_Icc l) (intervalIntegrable_const (c:=G/2)) g
  rw [intervalIntegral.integral_const,smul_eq_mul] at h
  linarith only [at_five,jr1965f_integral_recurrence (by norm_num) l,h]

theorem lower_constant :
    basePrice < exp (-eulerMascheroniConstant)/0.1 * jr1965f (0.499975/0.1) := by
  have t : 0 < log 4 + jurkatRichertJ - 0.000125 := by
    have g := Real.sum_range_le_log_div (by norm_num : (0:ℝ) ≤ 3/5) (by norm_num) 1
    norm_num [sum_range_succ] at g
    linarith only [g,jurkatRichertJ_nonneg]
  have e : exp (-eulerMascheroniConstant)*exp eulerMascheroniConstant = 1 := by
    rw [←Real.exp_add,neg_add_cancel,Real.exp_zero]
  have a := mul_le_mul_of_nonneg_left near_five (exp_pos (-eulerMascheroniConstant)).le
  rw [← mul_assoc,show exp (-eulerMascheroniConstant)* G = 2 by linarith only [e]] at a
  rw [show (0.499975:ℝ)/0.1=4.99975 by norm_num,basePrice,div_eq_mul_inv,
    show (0.1:ℝ)⁻¹=10 by norm_num]
  linarith only [a,t]

#print axioms near_five
#print axioms lower_constant
end
end GapTwo.Chen
