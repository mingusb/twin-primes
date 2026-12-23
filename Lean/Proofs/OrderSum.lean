module
public import MiddleCount

@[expose] public section


/-! A weighted sum over multiplicative orders bounds the contribution
of all intermediate divisors without an asymptotic error term. -/
namespace SingleBase.Pom
open Finset Real
noncomputable section

def toll (u q : ℝ) := exp u*(-q/2+2*q^2) + exp u/(16*u)

theorem reciprocity {N H A : ℕ} {u q : ℝ} (b : Budget u q)
    (eq : (N:ℝ) = exp (exp u)) (bound : (H:ℝ) ≤ exp (exp u*q))
    {d : ℕ} (hd : d ∈ middleSet A N H) :
    1 / (d:ℝ) ≤ exp (exp u*(-q/2+2*q^2)) * (d:ℝ)^(q/2-1) := by
  have e := mem_filter.mp hd
  have dp : 0 < (d:ℝ) := by exact_mod_cast (mem_Icc.mp e.1).1
  have lim : exp (exp u) ≤ d * exp (4*(exp u*q)) := by
    rw [← eq,show (4:ℝ) = ↑(4:ℕ) by norm_num, exp_nat_mul]
    apply le_trans _ (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
      (by positivity) bound 4) (show (0:ℝ) ≤ d by positivity))
    exact_mod_cast e.2.1.le
  have le := log_le_log (exp_pos _) lim
  rw [log_exp,log_mul dp.ne' (exp_pos _).ne',log_exp] at le
  rw [rpow_sub_one dp.ne',← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ dp.le
  rw [rpow_def_of_pos dp,← exp_add,one_le_exp_iff]
  linarith only [mul_le_mul_of_nonneg_right le b.positive.le]

theorem grouped {j : ℕ} {N H A : ℕ} {u q : ℝ} (b : Budget u q)
    (eq : (N:ℝ) = exp (exp u)) (bound : (H:ℝ) ≤ exp (exp u*q))
    (ha : 1 < A) (sz : A ≤ 2^j) (pj : 0 < j) (size : (j:ℝ) ≤ (exp u)^2)
    {m : ℕ} (hm : m ∈ Icc 1 N) :
    ∑ d ∈ middleSet A N H with period A d = m, 1 / (d:ℝ) ≤ exp (toll u q) := by
  have lo : 0 < m := (mem_Icc.mp hm).1
  have h : log m ≤ exp u := (log_le_log
    (by exact_mod_cast lo : 0 < (m:ℝ)) (Nat.cast_le.mpr
      (mem_Icc.mp hm).2)).trans_eq (by rw [eq,log_exp])
  apply (sum_le_sum fun d hd => reciprocity b eq bound (mem_filter.mp hd).1).trans
  rw [← mul_sum, toll,exp_add]
  apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
  apply b.uniform lo h ha sz pj size
  intro d hd
  obtain ⟨a,c⟩ := mem_filter.mp hd
  exact ⟨Nat.ne_of_gt (mem_Icc.mp (mem_filter.mp a).1).1,c⟩

theorem summed {j : ℕ} {N H A : ℕ} {u q : ℝ} (b : Budget u q)
    (eq : (N:ℝ) = exp (exp u)) (bound : (H:ℝ) ≤ exp (exp u*q))
    (ha : 1 < A) (sz : A ≤ 2^j) (pj : 0 < j) (size : (j:ℝ) ≤ (exp u)^2) :
    ∑ d ∈ middleSet A N H, 1 / (period A d:ℝ) * (1 / (d:ℝ)) ≤ 3*exp u * exp (toll u q) := by
  have sub (d) (h : d ∈ middleSet A N H) : period A d ∈ Icc 1 N :=
    mem_Icc.mpr (mem_filter.mp h).2.2
  rw [← sum_fiberwise_of_maps_to sub]
  have hu : 0 ≤ u := by linarith [b.high]
  apply le_trans _ (mul_le_mul_of_nonneg_right
    (enough_logs (one_le_exp_iff.mpr hu) eq) (exp_pos (toll u q)).le)
  rw [sum_mul]
  refine sum_le_sum fun m hm => ?_
  apply le_trans _ (mul_le_mul_of_nonneg_left (grouped b eq bound ha sz pj size hm)
    (show (0:ℝ) ≤ 1 / (m:ℝ) by positivity))
  rw [mul_sum]
  exact (sum_congr rfl fun d hd => by rw [(mem_filter.mp hd).2]).le

end
end SingleBase.Pom
