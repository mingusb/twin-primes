module
public import MathlibNt.Wu2004MeanValue.SmallSource
public import MathlibNt.Wu2004MeanValue.OpenIntervals
public import MathlibNt.SieveTheory.LiuPanLiMainTermEnvelope

@[expose] public section


/-!
# Weight payment for the actual Wu AP discrepancy

The elementary envelope below is for arbitrary bounded coefficients, not
the special Liu semiprime coefficient. The source sum precedes its absolute
value, and one residue is retained across all its coordinates.
-/

namespace Wu2004MeanValue

open Classical Finset
open scoped BigOperators
open AnalyticNumberTheory.Sieve
open MathlibNt.SieveTheory MathlibNt.SieveTheory.LiuWeight
open MathlibNt.SieveTheory.Richert1969

noncomputable section

def actualAPError (S : Finset ℕ) (f r : ℕ → ℝ) (d b : ℕ) : ℝ :=
  |∑ m ∈ S.filter (fun m => m.Coprime d),
    f m * ebar ((m : ℝ) * r m) d b m|

theorem actualAPError_nonneg (S : Finset ℕ) (f r : ℕ → ℝ) (d b : ℕ) :
    0 ≤ actualAPError S f r d b := abs_nonneg _

theorem ap_source_reciprocal_bound (x : ℝ) (S : Finset ℕ) (hx : 2 ≤ x)
    (hS : ∀ m ∈ S, 1 ≤ m ∧ (m : ℝ) ≤ x) :
    (∑ m ∈ S, (1 : ℝ) / m) ≤ 1 + Real.log x := by
  have hsub : S ⊆ Icc 1 ⌊x⌋₊ :=
    fun m hm => mem_Icc.mpr ⟨(hS m hm).1, Nat.le_floor (hS m hm).2⟩
  calc
    _ ≤ ∑ m ∈ Icc 1 ⌊x⌋₊, (1 : ℝ) / m := by
      exact sum_le_sum_of_subset_of_nonneg hsub (by intros; positivity)
    _ = liuHarmonic ⌊x⌋₊ := by simp [liuHarmonic, one_div]
    _ ≤ 1 + Real.log (⌊x⌋₊ : ℝ) := liuHarmonic_le_one_add_log _
    _ ≤ _ := by
      gcongr
      · exact_mod_cast (show 0 < ⌊x⌋₊ from
          lt_of_lt_of_le (by norm_num : 0 < 2) (Nat.le_floor hx))
      · exact Nat.floor_le (by linarith)

theorem wuLi_abs_le_linear {r : ℝ} (hr : 2 ≤ r) :
    |wuLi r| ≤ liuPanLiEnvelopeConstant 0 * r := by
  have hlog : Real.log 2 ≤ Real.log r := Real.log_le_log (by norm_num) hr
  calc
    _ ≤ liuLogarithmicIntegralUpperConstant 0 * r / Real.log r :=
      liuLogarithmicIntegral_abs_le 0 hr
    _ ≤ liuLogarithmicIntegralUpperConstant 0 * r / Real.log 2 := by
      exact div_le_div_of_nonneg_left
        (mul_nonneg (liuLogarithmicIntegralUpperConstant_nonneg 0) (by linarith))
        (Real.log_pos (by norm_num)) hlog
    _ = _ := by unfold liuPanLiEnvelopeConstant; ring





theorem ap_totient_ratio_le_log (x : ℝ) (d : ℕ) (hx : 2 ≤ x)
    (hd : 0 < d) (hdx : (d : ℝ) ≤ x) :
    (d : ℝ) / Nat.totient d ≤ richertReciprocalTotientConstant * Real.log x := by
  have h := reciprocal_totient_le_richertConstant_log_div
    (Nat.le_floor hx) hd (Nat.le_floor hdx)
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have h' := mul_le_mul_of_nonneg_left h hdR.le
  have hratio : (d : ℝ) / Nat.totient d ≤
      richertReciprocalTotientConstant * Real.log (⌊x⌋₊ : ℝ) := by
    calc
      _ = (d : ℝ) * (1 / (Nat.totient d : ℝ)) := by ring
      _ ≤ d * (richertReciprocalTotientConstant * Real.log (⌊x⌋₊ : ℝ) / d) := h'
      _ = _ := by field_simp
  apply hratio.trans
  apply mul_le_mul_of_nonneg_left _ richertReciprocalTotientConstant_pos.le
  exact Real.log_le_log
    (by exact_mod_cast (show 0 < ⌊x⌋₊ from lt_of_lt_of_le (by norm_num : 0 < 2)
      (Nat.le_floor hx))) (Nat.floor_le (by linarith))


end
end Wu2004MeanValue