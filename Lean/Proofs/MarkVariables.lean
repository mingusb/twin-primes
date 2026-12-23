module
public import MarkArea

@[expose] public section


/-! The two original integrals against prime harmonic measure.
On [2/7,3/10] insert the new residual exponent 1-5t/2. On the rest
keep the previous residual exponent 11/20-t and the disjoint saving. -/
namespace PrimeWindows.Benchmark.Marked
open SieveDigits PrimeWindows.Triple Real MeasureTheory Filter
open scoped Topology
noncomputable section


def shoulder (t : ℝ) := 2/(t*(11/20-t))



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




end
end PrimeWindows.Benchmark.Marked
