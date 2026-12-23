module
public import Reprice
public import PairSource

@[expose] public section


/-! The equality in (10.1) is exact, including the pair rectangle.
Only the discrete sieve estimate should be supplied by the user. -/
namespace Calculator.TwinCharge
open Real Filter MeasureTheory Set PrimeWindows PrimeWindows.Benchmark
open PrimeWindows.Benchmark.SieveDigits PrimeWindows.PairBand
noncomputable section
set_option maxHeartbeats 1600000

def one (a t : ℝ) := log ((R t-a)/a)/(t*R t)

theorem cell_exact {t : ℝ} (h : T t) :
    ∫ u in Icc (0.12313:ℝ) 0.163, 1/(t*u*(R t-u)) = one 0.12313 t - one 0.163 t := by
  have pt : 0 < t := lt_of_lt_of_le (by norm_num) h.1
  have m := (span h).1
  have pr : 0 < R t := by linarith
  have signs (u : ℝ) (hu : u ∈ uIcc (0.12313:ℝ) 0.163) :
      0 < u ∧ 0 < R t-u := by
    rw [uIcc_of_le (by norm_num)] at hu
    exact ⟨lt_of_lt_of_le (by norm_num) hu.1,by linarith only [m,hu.2]⟩
  have integ : IntervalIntegrable (fun u => 1/(t*u*(R t-u))) volume 0.12313 0.163 :=
    (continuousOn_const.div (show Continuous (fun u : ℝ => t*u*(R t-u)) by fun_prop).continuousOn (fun u hu => by
      obtain ⟨a,b⟩ := signs u hu
      exact (mul_pos (mul_pos pt a) b).ne')).intervalIntegrable
  have deriv (u : ℝ) (hu : u ∈ uIcc (0.12313:ℝ) 0.163) :
      HasDerivAt (fun v => (log v-log (R t-v))/(t*R t)) (1/(t*u*(R t-u))) u := by
    obtain ⟨a,b⟩ := signs u hu
    have d := hasDerivAt_id' u
    convert ((d.log a.ne').sub ((d.const_sub (R t)).log b.ne')).div_const (t*R t) using 1
    field_simp
    ring
  rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le (by norm_num),
    intervalIntegral.integral_eq_sub_of_hasDerivAt deriv integ]
  unfold one
  rw [log_div (by linarith : R t - 0.12313 ≠ 0) (by norm_num),
      log_div (by linarith : R t - 0.163 ≠ 0) (by norm_num)]
  ring

theorem one_integrable {a : ℝ} (p : 0 < a) (h : a ≤ 0.163) :
    IntervalIntegrable (one a) volume 0.24589 0.264 := by
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le (by norm_num)]
  have cr : Continuous R := by unfold R; fun_prop
  unfold one
  apply ContinuousOn.div
  · apply ContinuousOn.log (by fun_prop)
    intro t ht
    have s : 0 < R t-a := by linarith only [(span ht).1,h]
    exact (div_pos s p).ne'
  · exact (continuous_id.mul cr).continuousOn
  · intro t ht
    exact (mul_pos (lt_of_lt_of_le (by norm_num) ht.1)
      (lt_of_lt_of_le (by norm_num) (span ht).1)).ne'

theorem cancellation : PairBand.price = normal-area := by
  let f (x : ℝ × ℝ) := 1/(x.1*x.2*(R x.1-x.2))
  have c : ContinuousOn f region :=
    continuousOn_const.div (show Continuous (fun x : ℝ × ℝ => x.1*x.2*(R x.1-x.2)) by unfold R; fun_prop).continuousOn (fun _ h => (denominator h.1 h.2).1.ne')
  have I := c.integrableOn_compact (μ:=volume.prod volume) (isCompact_Icc.prod isCompact_Icc)
  change (∫ z in region, f z ∂(volume.prod volume)) =
    (∫ t in (0.24589:ℝ)..0.264, one 0.12313 t) - (∫ t in (0.24589:ℝ)..0.264, one 0.163 t)
  unfold region at *
  rw [setIntegral_prod _ I,← intervalIntegral.integral_sub
    (one_integrable (by norm_num) (by norm_num)) (one_integrable (by norm_num) le_rfl),
    intervalIntegral.integral_of_le (by norm_num),← integral_Icc_eq_integral_Ioc]
  exact setIntegral_congr_fun measurableSet_Icc (fun _ h => cell_exact h)

#print axioms cancellation
end
end Calculator.TwinCharge
