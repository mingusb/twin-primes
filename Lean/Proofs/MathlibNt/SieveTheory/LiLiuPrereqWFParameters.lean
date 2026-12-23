module
public import MathlibNt.SieveTheory.LiLiuPrereqWFRounding
public import MathlibNt.SieveTheory.LiLiuPrereqWFZeroDensity

@[expose] public section


/-!
# Parameters for the rounded, moving-range density estimate

The coordinate depends on `D, ε` only, never on a prime carrier, density,
or truncation depth. Increasing the product constant to `max K 2` incurs
the displayed absolute factor in `exp (sqrt K)`.
-/

namespace MathlibNt.SieveTheory.LiLiuPrereqWF.SmallRosser

open Finset
open scoped Classical






/-- The precise `s` in the moving-range envelope is retained. -/
theorem moving_envelope_le_exp_one {t s : ℝ} (hs : 0 < s) (ht : s ^ 13 ≤ t) :
    (1 + s ^ 12 / t) ^ s ≤ Real.exp 1 := by
  have ht0 : 0 < t := lt_of_lt_of_le (pow_pos hs 13) ht
  have hdiv : s ^ 12 / t ≤ 1 / s := by
    apply (div_le_div_iff₀ ht0 hs).mpr
    simpa only [one_mul, ← pow_succ] using ht
  have hbase : 1 + s ^ 12 / t ≤ Real.exp (1 / s) :=
    (add_le_add le_rfl hdiv).trans (by
      simpa only [add_comm] using Real.add_one_le_exp (1 / s))
  calc
    (1 + s ^ 12 / t) ^ s ≤ (Real.exp (1 / s)) ^ s :=
      Real.rpow_le_rpow (by positivity) hbase hs.le
    _ = Real.exp 1 := by
      rw [Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp]
      congr 1
      field_simp

/-- The actual shape of the source's moving endpoint, with `d = 12`. -/
theorem moving_range_of_power_budget {R s : ℝ} (hR : 0 < R) (hs : 1 ≤ s)
    (hbudget : s ^ 13 ≤ Real.log R) (hlog : Real.exp 1 ≤ Real.log R) :
    s ≤ (Real.log R) ^ (1 / 12 : ℝ) * Real.log (Real.log (27 * R)) := by
  have hs0 : 0 ≤ s := by linarith
  have hpow : s ^ 12 ≤ s ^ 13 := by
    simpa only [mul_one, ← pow_succ] using
      mul_le_mul_of_nonneg_left hs (pow_nonneg hs0 12)
  have hroot := Real.rpow_le_rpow (pow_nonneg hs0 12) (hpow.trans hbudget)
    (by norm_num : (0 : ℝ) ≤ 1 / 12)
  rw [← Real.rpow_natCast_mul hs0 12 (1 / 12)] at hroot
  norm_num at hroot
  have hlog27 : Real.log R ≤ Real.log (27 * R) :=
    Real.log_le_log hR (by linarith)
  have hloglog : 1 ≤ Real.log (Real.log (27 * R)) := by
    have hh := Real.log_le_log (Real.exp_pos 1) (hlog.trans hlog27)
    simpa only [Real.log_exp] using hh
  exact hroot.trans (by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hloglog
      (Real.rpow_nonneg (lt_of_lt_of_le (Real.exp_pos 1) hlog).le _))





end MathlibNt.SieveTheory.LiLiuPrereqWF.SmallRosser
