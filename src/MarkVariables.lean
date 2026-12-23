import MarkArea

/-! The two original integrals against prime harmonic measure.
On [2/7,3/10] insert the new residual exponent 1-5t/2. On the rest
keep the previous residual exponent 11/20-t and the disjoint saving. -/
namespace PrimeWindows.Benchmark.Marked
open SieveDigits PrimeWindows.Triple Real MeasureTheory Filter
open scoped Topology
noncomputable section

def body (t : ℝ) :=
  2*(1+correction (12*(1-5*t/2)-3))/(t*(1-5*t/2))

def shoulder (t : ℝ) := 2/(t*(11/20-t))

theorem substitute (t : ℝ) (h : t ∈ Set.uIcc (2/7:ℝ) (3/10)) :
    body t = 30 * integrand (9-30*t) := by
  rw [Set.uIcc_of_le (by norm_num : (2/7:ℝ) ≤ 3/10)] at h
  have i : 0 < t := by linarith [h.1]
  have a : 0 < 1-5*t/2 := by linarith [h.2]
  have b : 0 < 9-(9-30*t) := by linarith
  have c : 0 < 3+(9-30*t) := by linarith
  unfold body integrand
  rw [show 12*(1-5*t/2)-3 = 9-30*t by ring]
  rw [← mul_div_assoc,div_eq_div_iff (mul_pos i a).ne' (mul_pos b c).ne']
  ring

theorem first_change : (∫ t in (2/7:ℝ)..(3/10:ℝ), body t) = first := by
  rw [intervalIntegral.integral_congr (show Set.EqOn body
    (fun t => 30*integrand (9-30*t)) (Set.uIcc (2/7:ℝ) (3/10)) from
    fun t ht => substitute t ht)]
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_comp_sub_mul
    integrand (by norm_num : (30:ℝ) ≠ 0)]
  norm_num [first,smul_eq_mul]
  ring

def shoulderPrim (t : ℝ) := 40/11 * log (t/(11/20-t))

theorem shoulder_deriv (t : ℝ) (h : t ∈ Set.uIcc (3/10:ℝ) (1/3)) :
    HasDerivAt shoulderPrim (shoulder t) t := by
  rw [Set.uIcc_of_le (by norm_num : (3/10:ℝ) ≤ 1/3)] at h
  have i : 0 < t := by linarith [h.1]
  have j : 0 < 11/20-t := by linarith [h.2]
  have a := hasDerivAt_id' t
  have d := a.div (a.const_sub (11/20)) j.ne'
  have s := (d.log (div_ne_zero i.ne' j.ne')).const_mul (40/11)
  convert s using 1
  · rfl
  unfold shoulder
  norm_num
  field_simp [show 11-20*t ≠ 0 by linarith]
  ring

set_option maxHeartbeats 960000 in
theorem last_change : (∫ t in (3/10:ℝ)..(1/3:ℝ), shoulder t) = last := by
  have h : ContinuousOn shoulder (Set.uIcc (3/10) (1/3)) := by
    unfold shoulder
    have v : Continuous (fun t : ℝ => t*(11/20-t)) := by fun_prop
    refine (continuous_const (y:=(2:ℝ))).continuousOn.div v.continuousOn ?_
    intro t ht
    rw [Set.uIcc_of_le (by norm_num : (3/10:ℝ) ≤ 1/3)] at ht
    exact (mul_pos (by linarith [ht.1] : 0 < t)
      (by linarith [ht.2] : 0 < 11/20-t)).ne'
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt shoulder_deriv h.intervalIntegrable]
  unfold shoulderPrim last
  rw [← mul_sub,← log_div (by norm_num) (by norm_num)]
  norm_num

def linearPrice : ℝ := (∫ t in (2/7:ℝ)..(3/10:ℝ), body t)
  + ∫ t in (3/10:ℝ)..(1/3:ℝ), shoulder t

theorem discount : 0.00809441231 < 0.111039+1.169696-linearPrice := by
  rw [linearPrice,first_change,last_change]
  exact shrink

#print axioms discount

end
end PrimeWindows.Benchmark.Marked
