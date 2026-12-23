import MarkLog

/-! Exact integration of an upper polynomial for the changed rows
of the linear sieve. The substitution is z = 9-30t, with end points
3/7 and 0. The residual is nonnegative on the entire interval. -/
namespace PrimeWindows.Benchmark.Marked
open SieveDigits PrimeWindows.Triple Real MeasureTheory Filter
open scoped Topology
noncomputable section

def poly : List ℝ :=
  [8/9,-16/81,218/729,-1456/6561,18067/118098,-269639/2657205,3239129/47829690,-13957744/301327047,3555391313/108477736920,-11739496337/488149816140,802615205827/43933483452600,-15564302530771/1087353715451850,40981313166949/3558612159660600,-4338579237706081/457993384948319220,208205320328636977/26230530228858282600,-686452335893536313/324602811582121247175,364367611125338801/476967396610463873400]
def integrand (z : ℝ) :=
  24*(1+correction z)/((9-z)*(3+z))
def first : ℝ := ∫ z in (0:ℝ)..3/7, integrand z
def last : ℝ := 40/11 * log (50/39)

set_option maxHeartbeats 3200000 in
theorem identity (z : ℝ) :
    value poly 0 z * ((9-z)*(3+z)) =
    24*(1+prim coefficients 0 z) +
      (364367611125338801/476967396610463873400*(6-z) + 686452335893536313/324602811582121247175)*z^17 := by
  norm_num [poly,value,coefficients,prim]
  ring

theorem majorize {z : ℝ} (p : z ∈ Set.Icc (0:ℝ) (3/7)) :
    integrand z ≤ value poly 0 z := by
  have a := p.1
  have b := p.2
  have w : 0 < 9-z := by linarith
  rw [integrand,div_le_iff₀ (by positivity),identity]
  have r : 0 < 6-z := by linarith
  exact le_trans (b:=24*(1+prim coefficients 0 z)) (by linarith only [correction_bound a])
    (le_add_of_nonneg_right (by positivity))

set_option maxHeartbeats 2300000 in
theorem first_cap : first < 0.36914473569 := by
  have i := (cont poly 0).intervalIntegrable (μ:=volume) 0 (3/7)
  have j : IntervalIntegrable integrand volume 0 (3/7) := by
    have a : ContinuousOn integrand (Set.uIcc 0 (3/7)) := by
      have c := correction_cont
      unfold integrand
      refine (show Continuous (fun z : ℝ => 24*(1+correction z)) by fun_prop).continuousOn.div
        (show Continuous (fun z : ℝ => (9-z)*(3+z)) by fun_prop).continuousOn ?_
      intro z h
      rw [Set.uIcc_of_le (by norm_num : (0:ℝ) ≤ 3/7)] at h
      have u : 0 < 9-z := by linarith [h.2]
      have v : 0 < 3+z := by linarith [h.1]
      exact (mul_pos u v).ne'
    exact a.intervalIntegrable
  have m := intervalIntegral.integral_mono_on (by norm_num) j i (fun _ h => majorize h)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => derivative poly x 0) i] at m
  exact m.trans_lt (by norm_num [poly,prim])

set_option maxHeartbeats 2200000 in
theorem last_cap : last < 0.903495852 := by
  have h : log (50/39) < 0.903495852*(11/40) := by
    rw [log_lt_iff_lt_exp (by norm_num)]
    refine lt_of_lt_of_le ?_ (Real.sum_le_exp_of_nonneg (by norm_num) 13)
    norm_num [Finset.sum_range_succ,Nat.factorial]
  unfold last
  linarith only [h]

theorem shrink : 0.00809441231 < 0.111039+1.169696-(first+last) := by
  linarith only [first_cap,last_cap]

#print axioms shrink

end
end PrimeWindows.Benchmark.Marked
