module
public import TwinSpecification
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.FieldSimp

@[expose] public section


/-! Auxiliary inequalities from the previous computations, restricted to
the definitions and estimates used by this proof. -/
namespace ShiftParity
open ArithmeticFunction
noncomputable section
variable {n k : ℕ}

def rough (k n : ℕ) := n < n.minFac^k

theorem countLimit (a : 2 ≤ n) (v : rough k n) : cardFactors n < k := by
  have u : n.minFac ^ cardFactors n ≤ n := by
    rw [cardFactors_apply]
    have h := List.pow_length_le_prod n.primeFactorsList n.minFac (by
      intro p b
      obtain ⟨pr,d⟩ := (Nat.mem_primeFactorsList (by omega : n ≠ 0)).mp b
      exact Nat.minFac_le_of_dvd pr.two_le d)
    rwa [Nat.prod_primeFactorsList (by omega : n ≠ 0)] at h
  by_contra! h
  exact Nat.not_le.mpr v ((Nat.pow_le_pow_right
    (Nat.minFac_prime (by omega : n ≠ 1)).pos h).trans u)

end
end ShiftParity

namespace ShiftVolume
open Finset Real
noncomputable section

def stop : ℝ := log (32/9)
def integrand (u : ℝ) := u * exp u / (1 + exp u)
def majorant (u : ℝ) := u^1/2 + u^2/4 - 3*u^4/200

theorem location : 1.26850 < stop ∧ stop < 1.26852 := by
  rw [stop,show (32:ℝ)/9=2^5/3^2 by norm_num,log_div (by norm_num) (by norm_num),
    log_pow,log_pow]
  push_cast
  constructor <;> linarith only [log_two_gt_d9,log_two_lt_d9,log_three_gt_d9,log_three_lt_d9]

lemma rational {u t : ℝ} (l : 0 ≤ u) (h : u ≤ 1.27) (c : t+t^3/3 ≤ u/2) :
    t ≤ u/2 - 3*u^3/100 := by
  by_cases a : 9*u/20 ≤ t
  · have b := pow_le_pow_left₀ (by positivity) a 3
    linarith only [b,c,pow_nonneg l 3]
  have b := pow_le_pow_left₀ l h 2
  linarith only [a,l,mul_le_mul_of_nonneg_left b l]

theorem bound (u : ℝ) (w : u ∈ Set.Icc 0 stop) :
    integrand u ≤ majorant u := by
  have l := w.1
  have h : u ≤ 1.27 := by linarith [w.2,location.2]
  let t := (exp u - 1) / (1 + exp u)
  have e := exp_pos u
  have a : 0 ≤ t := div_nonneg (sub_nonneg.mpr (one_le_exp_iff.mpr l)) (by positivity)
  have b : t < 1 := (div_lt_one (by positivity : 0 < 1 + exp u)).mpr (by linarith)
  have f : (1+t)/(1-t) = exp u := by
    rw [div_eq_iff (by linarith : 1-t≠0)]
    unfold t
    field_simp
    ring
  have c := Real.sum_range_le_log_div a b 2
  rw [f,log_exp] at c
  norm_num [sum_range_succ] at c
  have g := rational (t:=t) l h (by linarith)
  have id : integrand u = u*(1+t)/2 := by
    unfold integrand t
    field_simp
    ring
  rw [id,majorant,pow_one]
  linarith only [mul_le_mul_of_nonneg_left g l]

end
end ShiftVolume


namespace RoughLaw
open Real MeasureTheory Set ShiftVolume
noncomputable section
variable {t : ℝ}

lemma intPoly (x : ℝ) : (∫ u in (0:ℝ)..x, majorant u) =
    x^2/4 + x^3/12 - 3*x^5/1000 := by
  have a : Continuous (fun u : ℝ => u^1/2) := by fun_prop
  have b : Continuous (fun u : ℝ => u^2/4) := by fun_prop
  have c : Continuous (fun u : ℝ => 3*u^4/200) := by fun_prop
  have ab : Continuous (fun u : ℝ => u^1/2 + u^2/4) := by fun_prop
  unfold majorant
  rw [intervalIntegral.integral_sub (ab.intervalIntegrable _ _)
    (c.intervalIntegrable _ _),
    intervalIntegral.integral_add (a.intervalIntegrable _ _) (b.intervalIntegrable _ _)]
  simp only [intervalIntegral.integral_div,intervalIntegral.integral_const_mul,integral_pow]
  norm_num
  ring

theorem major (l : 0 ≤ t) (u : t ≤ stop) :
    (∫ x in (0:ℝ)..t, integrand x) ≤ t^2/4 + t^3/12 - 3*t^5/1000 := by
  have a : Continuous integrand := by
    unfold integrand
    exact (continuous_id.mul continuous_exp).div (continuous_const.add continuous_exp)
      (fun x => by have := exp_pos x; positivity)
  have b : Continuous majorant := by unfold majorant;fun_prop
  rw [←intPoly]
  exact intervalIntegral.integral_mono_on l (a.intervalIntegrable _ _)
    (b.intervalIntegrable _ _) (fun x h => bound x ⟨h.1,h.2.trans u⟩)


theorem upperCoefficient :
    4*(1 + ∫ x in (0:ℝ)..log 2, integrand x) < 4.59 := by
  have l : 0 ≤ log 2 := log_nonneg (by norm_num)
  have g := major l (by linarith [location.1,log_two_lt_d9])
  have i := pow_le_pow_left₀ l log_two_lt_d9.le 2
  have j := pow_le_pow_left₀ l log_two_lt_d9.le 3
  have k := pow_le_pow_left₀ (by norm_num) log_two_gt_d9.le 5
  linarith only [g,i,j,k]


#print axioms upperCoefficient
end
end RoughLaw
