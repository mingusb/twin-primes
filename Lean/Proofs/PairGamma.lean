module
public import PairPool

@[expose] public section


/-! Match the coefficient used in E20 and E21 to the Euler constant. -/
namespace Calculator.TwinCharge.Ceiling
open Real Finset Filter
open scoped Topology
noncomputable section

def fixup (t : ℝ) := t/2-t^2/12

def remainder (t : ℝ) :=
  Real.log (1+t) - (t/(1+t) + fixup t - fixup (t/(1+t)))

theorem df (t : ℝ) : HasDerivAt fixup (1/2-2*t/12) t := by
  have d := hasDerivAt_id' t
  unfold fixup
  convert (d.div_const 2).sub ((d.pow 2).div_const 12) using 1; norm_num

set_option maxHeartbeats 1400000 in
theorem dr {t : ℝ} (h : 0 ≤ t) :
    HasDerivAt remainder (t^4/(6*(t+1)^3)) t := by
  have d := hasDerivAt_id' t
  have y := d.const_add (1:ℝ)
  have nz : 1+t ≠ 0 := by positivity
  have e := d.div y nz
  have b := (df (t/(1+t))).comp t e
  unfold remainder
  convert (y.log nz).sub ((e.add (df t)).sub b) using 1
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

theorem step {n : ℕ} (hn : 0 < n) : bound (n+1) ≤ bound n := by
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

theorem cap_sixteen : eulerMascheroniConstant ≤ bound 16 := by
  have tend : Tendsto bound atTop (𝓝 eulerMascheroniConstant) := by
    have ct : Continuous fixup := by unfold fixup; fun_prop
    have h := ct.continuousAt.tendsto.comp
      (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
    unfold bound
    simpa [Function.comp_def,show fixup 0 = 0 by norm_num [fixup]] using
      tendsto_harmonic_sub_log.sub h
  apply le_of_tendsto tend
  filter_upwards [eventually_ge_atTop 16] with n hn
  induction n, hn using Nat.le_induction with
  | base => exact le_rfl
  | succ k hk ih => exact (step (by omega)).trans ih

theorem gamma_bound : eulerMascheroniConstant < 0.577215793 := by
  apply lt_of_le_of_lt cap_sixteen
  have u : 4*0.6931471803 < log (16:ℝ) := by
    rw [show (16:ℝ) = 2^4 by norm_num,log_pow]
    norm_num
    linarith only [Real.log_two_gt_d9]
  unfold bound
  norm_num [fixup]
  linarith only [u]

set_option maxHeartbeats 1800000 in
theorem exp_upper : exp eulerMascheroniConstant < 1.781072647 := by
  apply lt_trans (Real.exp_lt_exp.mpr gamma_bound)
  apply lt_of_le_of_lt (Real.exp_bound' (by norm_num) (by norm_num) (show 0 < 14 by decide))
  norm_num [sum_range_succ,Nat.factorial]

theorem price : 3.26565567 < li ∧ li < 3.26565611 := by
  unfold li
  rw [exp_neg,← div_eq_mul_inv]
  exact ⟨(lt_div_iff₀ (exp_pos _)).mpr (by linarith only [exp_upper]),
    (div_lt_iff₀ (exp_pos _)).mpr (by linarith only [PrimeWindows.Benchmark.SieveDigits.exp_floor])⟩
#print axioms price
end
end Calculator.TwinCharge.Ceiling
