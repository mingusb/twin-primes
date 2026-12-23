module
public import ConductorLog

@[expose] public section


namespace PrimeWindows.Brun.Pole.Gu
open Real Set MeasureTheory Finset Filter Topology
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 4600

theorem bound_scale (b : ℝ) {v : ℝ} (hv : V ≤ v) :
    scale b (v-V) ≤ (16/b^2*(1+eps)) / v^2 := by
  have vp : 0 < v := lt_of_lt_of_le (by norm_num [V]) hv
  have ep : 0 < eps := by norm_num [eps]
  have e : exp (-(v-V)/8) ≤ 1 := exp_le_one_iff.mpr (by linarith)
  have k : v ≤ U+(v-V) := by norm_num [U,V]; linarith
  have h : 0 ≤ 16/b^2*v := by positivity
  unfold scale
  rw [show V+(v-V)=v by ring]
  refine (mul_le_mul_of_nonneg_left (show (1+eps*exp (-(v-V)/8))/(U+(v-V))^3 ≤
     (1+eps)/v^3 from div_le_div₀ (by positivity) (by nlinarith)
      (by positivity) (pow_le_pow_left₀ vp.le k _)) h).trans ?_
  have j : v*((1+eps)/v^3) = (1+eps)/v^2 := by field_simp
  rw [mul_assoc,j,mul_div_assoc]

theorem small (b : ℝ) (n : ℕ) :
    scalar b n ≤ (16/b^2*(1+eps))*debit n := by
  have ep : 0 < eps := by norm_num [eps]
  have coef : 0 ≤ 16/b^2*(1+eps) := by positivity
  unfold scalar
  split
  · rename_i hv
    have vp : 0 < log n := lt_of_lt_of_le (by norm_num [V]) hv
    have pos : 0 < (n:ℝ) := by
      by_contra! hn
      have z := le_antisymm hn (Nat.cast_nonneg n)
      simp [z] at vp
    have la : 3 ≤ (n:ℝ) := by
      have j := add_one_le_exp (log n)
      rw [exp_log pos] at j
      unfold V at hv
      linarith
    have h : ramp (log n) ≤ 1 := by
      have k := rise (stages (log n)).1 (stages (log n)).2 (le_refl 1)
      norm_num [ramp,cubic] at k ⊢
      exact k
    have vm := div_le_one_of_le₀ (ArithmeticFunction.vonMangoldt_le_log (n:=n)) vp.le
    have sy : 0 ≤ scale b (log n-V) := by
      have vi : 0 < V := by norm_num [V]
      have vu := U0
      have vz := sub_nonneg.mpr hv
      unfold scale
      positivity
    have ph : paidAt n ≤ 1/(n:ℝ) := div_le_div_of_nonneg_right h pos.le
    calc
      _ ≤ paidAt n * scale b (log n-V) :=
        mul_le_of_le_one_right (mul_nonneg (paid_nonneg _) sy) vm
      _ ≤ 1/(n:ℝ)*((16/b^2*(1+eps))/(log n)^2) :=
        mul_le_mul ph (bound_scale b hv) sy (by positivity)
      _ = (16/b^2*(1+eps))*(1/(n:ℝ)/(log n)^2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (price_log la) coef
  · exact mul_nonneg coef (debit_nn _)

theorem sums (b : ℝ) : Summable (scalar b) :=
  (series_debit.mul_left _).of_nonneg_of_le (scalar_nonneg b) (small b)

#print axioms sums
end
end PrimeWindows.Brun.Pole.Gu
