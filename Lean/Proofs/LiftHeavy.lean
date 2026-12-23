module
public import LiftHistogram

@[expose] public section


/-! A column in each fixed block of three consecutive composite
degrees carries enough mass to absorb a perturbation. -/
namespace GapTwo.Lift
open Strip Finset Filter Real Classical
open GapTwo.Moments
noncomputable section

theorem fixed_column {k : ℕ} (v : 0 < k) : ∀ᶠ X : ℕ in atTop,
    ∃ j ∈ Icc k (k+2), hurdle X / (8*(k:ℝ))^k ≤ (countAt X j:ℝ)*(ratioRate X)^j := by
  filter_upwards [supply v,rate_small,Drift.scale_limit.eventually (eventually_gt_atTop 0),
    eventually_gt_atTop 1] with X g r t x
  have z := Moving.positive x
  have h : 3 * (hurdle X / (8*(k:ℝ))^k) ≤
      ((Pool.survivors k X).card:ℝ) * (ratioRate X)^(k+2) := by
    have o : (8*(k:ℝ))^k = (4*(k:ℝ))^k * 2^k := by rw [←mul_pow];ring_nf
    rw [o,ratioRate,hurdle,pow_add,div_pow,div_pow,one_pow,one_pow,mul_pow (2:ℝ) (Drift.scale X) k]
    have m : 0 < forecast X * (Drift.scale X)^k := by positivity
    field_simp
    linarith only [g,m]
  have c : ((Pool.survivors k X).card:ℝ) ≤ ∑ j ∈ Icc k (k+2), (countAt X j:ℝ) :=
    by exact_mod_cast three_bins k X
  have b := h.trans (mul_le_mul_of_nonneg_right c (pow_nonneg r.1.le _))
  rw [Finset.sum_mul] at b
  by_contra! e
  have f := sum_lt_sum_of_nonempty (nonempty_Icc.mpr (show k ≤ k+2 by omega))
    (fun j hj => lt_of_le_of_lt (mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one r.1.le r.2 (mem_Icc.mp hj).2)
      (Nat.cast_nonneg (countAt X j))) (e j hj))
  rw [sum_const,nsmul_eq_mul,Nat.card_Icc,show k+2+1-k=3 by omega] at f
  norm_num at f
  exact f.not_ge b

theorem many_columns {K : ℕ} (a : 0 < K) (n : ℕ) :
    ∀ᶠ X : ℕ in atTop, ∀ i ≤ n, ∃ j ∈ Icc (K+3*i) (K+3*i+2),
    hurdle X / (8*((K+3*n:ℕ):ℝ))^(K+3*n) ≤ (countAt X j:ℝ)*(ratioRate X)^j := by
  have p := (eventually_all_finset (Icc K (K+3*n))).mpr (fun k u =>
    fixed_column (a.trans_le (mem_Icc.mp u).1))
  filter_upwards [p,eventually_gt_atTop 1] with X h x
  intro i w
  have t : 0 < K+3*i := by omega
  have z := Moving.positive x
  obtain ⟨j,hj,c⟩ := h (K+3*i) (mem_Icc.mpr (by omega))
  refine ⟨j,hj,le_trans ?_ c⟩
  apply div_le_div_of_nonneg_left (by unfold hurdle;positivity) (by positivity)
  have f : K+3*i ≤ K+3*n := by omega
  have l : (1:ℝ) ≤ ((K+3*i:ℕ):ℝ) := by exact_mod_cast t
  exact (pow_le_pow_right₀ (by linarith : (1:ℝ) ≤ 8*((K+3*i:ℕ):ℝ)) f).trans
    (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left (by exact_mod_cast f) (by norm_num)) _)


end
end GapTwo.Lift
