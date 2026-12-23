module
public import Mathlib.NumberTheory.Harmonic.EulerMascheroni
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Gap156

@[expose] public section


/-! Bound exp γ from below with 16 harmonic terms. The remainder sign
is proved by differentiation for all positive arguments. -/
namespace PrimeWindows.Benchmark.SieveDigits
open Real Finset Filter
open scoped Topology
noncomputable section

def fixup (t : ℝ) := t/2-t^2/12+t^4/120

def remainder (t : ℝ) :=
  t/(1+t) + fixup t - fixup (t/(1+t)) - Real.log (1+t)

theorem df (t : ℝ) : HasDerivAt fixup (1/2-2*t/12+4*t^3/120) t := by
  have d := hasDerivAt_id' t
  unfold fixup
  convert ((d.div_const 2).sub ((d.pow 2).div_const 12)).add
    ((d.pow 4).div_const 120) using 1; norm_num

set_option maxHeartbeats 1400000 in
theorem dr {t : ℝ} (h : 0 ≤ t) :
    HasDerivAt remainder (t^6*(t^2+5*t+5)/(30*(t+1)^5)) t := by
  have d := hasDerivAt_id' t
  have y := d.const_add (1:ℝ)
  have nz : 1+t ≠ 0 := by positivity
  have e := d.div y nz
  have b := (df (t/(1+t))).comp t e
  unfold remainder
  convert ((e.add (df t)).sub b).sub (y.log nz) using 1
  · rfl
  · field_simp
    ring

theorem sign {t : ℝ} (h : 0 ≤ t) : 0 ≤ remainder t := by
  have diff : DifferentiableOn ℝ remainder (Set.Ici 0) :=
    fun _ u => (dr u).differentiableAt.differentiableWithinAt
  have mono := monotoneOn_of_deriv_nonneg (convex_Ici (0:ℝ)) diff.continuousOn
    (diff.mono interior_subset) (fun x hx => by
      have v : 0 ≤ x := interior_subset hx
      rw [(dr v).deriv]
      positivity)
  simpa [show remainder 0 = 0 by norm_num [remainder,fixup]]
    using mono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr h) h

def bound (n : ℕ) := (harmonic n : ℝ) - log n - fixup (1/n)

theorem step {n : ℕ} (hn : 0 < n) : bound n ≤ bound (n+1) := by
  have h : 0 < (n:ℝ) := by positivity
  have eq : (1/(n:ℝ))/(1+1/n) = 1/(n+1:ℝ) := by field_simp
  have logeq : log (1+1/(n:ℝ)) = log (n+1:ℝ) - log n := by
    rw [← log_div (by positivity) h.ne',add_div,div_self h.ne']
  have t := sign (show 0 ≤ 1/(n:ℝ) by positivity)
  rw [remainder,eq,logeq] at t
  unfold bound
  rw [harmonic_succ]
  push_cast
  rw [← one_div ((n:ℝ)+1)]
  linarith only [t]

theorem floor_sixteen : bound 16 ≤ eulerMascheroniConstant := by
  have tend : Tendsto bound atTop (𝓝 eulerMascheroniConstant) := by
    have ct : Continuous fixup := by unfold fixup; fun_prop
    have h := ct.continuousAt.tendsto.comp
      (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
    unfold bound
    simpa [Function.comp_def,show fixup 0 = 0 by norm_num [fixup]] using
      tendsto_harmonic_sub_log.sub h
  apply ge_of_tendsto tend
  filter_upwards [eventually_ge_atTop 16] with n hn
  induction n, hn using Nat.le_induction with
  | base => exact le_rfl
  | succ k hk ih => exact ih.trans (step (by omega))

theorem gamma_bound : 0.5772156636 < eulerMascheroniConstant := by
  apply lt_of_lt_of_le _ floor_sixteen
  have u : log (16:ℝ) < 4*0.6931471808 := by
    rw [show (16:ℝ) = 2^4 by norm_num,log_pow]
    norm_num
    linarith only [Real.log_two_lt_d9]
  unfold bound
  norm_num [fixup]
  linarith only [u]

set_option maxHeartbeats 1800000 in
theorem exp_floor : 1.781072415 < exp eulerMascheroniConstant := by
  apply lt_trans _ (Real.exp_lt_exp.mpr gamma_bound)
  apply lt_of_lt_of_le _ (Real.sum_le_exp_of_nonneg (by norm_num) 14)
  norm_num [sum_range_succ,Nat.factorial]

#print axioms exp_floor

end
end PrimeWindows.Benchmark.SieveDigits
