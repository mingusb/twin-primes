module
public import Strip.SurvivorPrimes
public import MathlibNt.SieveTheory.LinearSieve.JurkatRichert.JurkatRichert1965ChenDelayFunctions

@[expose] public section


/-! Explicit first interval and normalization of the lower sieve
factor, using the Jurkat–Richert recurrence from goldbach-lean.
See also its LiLiuPrereqWFCoarseDensitySource and
LiLiuGoldbachG67ElementaryIntegral for the integral computation. -/
namespace Strip.Survivor.Ordinary
open Finset Real Filter Classical
open MathlibNt.SieveTheory.JurkatRichert1965ChenGammaOneQOne
open scoped Topology
noncomputable section

variable {s α : ℝ}

def coefficient (α : ℝ) := 2/α * log (α/(3/11)-1)
def correction (X : ℕ) (α B : ℝ) := B * (log (height X α)) ^ (-(1/3:ℝ))

theorem first_interval (a : 2 ≤ s) (b : s ≤ 4) :
    jr1965f s = 2 * exp eulerMascheroniConstant * log (s-1) / s := by
  let A := 2 * exp eulerMascheroniConstant
  have d (t : ℝ) (m : t ∈ Set.uIcc (2:ℝ) s) :
      HasDerivAt (fun t => A * log (t-1)) (jr1965F (t-1)) t := by
    rw [Set.uIcc_of_le a] at m
    rw [jr1965F_eq_of_le_three (by linarith [m.2])]
    have k := (((hasDerivAt_id' t).sub_const 1).log
      (by change t-1 ≠ 0; linarith [m.1])).const_mul A
    simpa [A,div_eq_mul_inv] using k
  have c : ContinuousOn (fun t => jr1965F (t-1)) (Set.Icc 2 s) :=
    continuousOn_jr1965F.comp (continuousOn_id.sub continuousOn_const)
      (by intro t m; change 0 < t-1; linarith [m.1])
  have r := jr1965f_integral_recurrence (v:=2) le_rfl a
  rw [jr1965f_initial le_rfl,mul_zero,zero_add,
    intervalIntegral.integral_eq_sub_of_hasDerivAt d (c.intervalIntegrable_of_Icc a)] at r
  norm_num at r
  rw [eq_div_iff (by linarith : s ≠ 0),mul_comm]
  exact r

theorem coefficient_eq (a : 6/11 < α) (b : α ≤ 5/8) :
    Barrier.K / (3/11) * jr1965f (α / (3/11)) = 2 * c₂ * coefficient α := by
  have p : 0 < α := by linarith
  rw [first_interval (by linarith) (by linarith),Barrier.K,coefficient,Real.exp_neg]
  field_simp

theorem factor_limit (a : 0 < α) (B : ℝ) :
    Tendsto (fun X => jr1965f (ratio X α) - correction X α B) atTop
      (𝓝 (jr1965f (α / (3/11)))) := by
  have k := ((tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<1/3)).comp
    (height_log a)).const_mul B
  have j := (continuousOn_jr1965f.continuousAt
    (Ioi_mem_nhds (by positivity : 0 < α/(3/11)))).tendsto.comp (ratio_limit a)
  have t := j.sub k
  rw [mul_zero,sub_zero] at t
  exact t

theorem main_limit (a : 6/11 < α) (b : α ≤ 5/8) (B : ℝ) :
    Tendsto (fun X =>
      Barrier.W (endpoint X) * log X * (jr1965f (ratio X α) - correction X α B) *
      (((primes X).card:ℝ) * log X / X)) atTop (𝓝 (2 * c₂ * coefficient α)) := by
  have t := (product_limit.mul (factor_limit (by linarith : 0 < α) B)).mul band_limit
  rw [mul_one,coefficient_eq a b] at t
  exact t

#print axioms main_limit
end
end Strip.Survivor.Ordinary
