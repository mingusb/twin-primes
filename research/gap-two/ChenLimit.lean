import ChenChain

namespace GapTwo.Chen
open Strip Strip.Survivor Finset Filter Real Classical
open Strip.Triple
open ArithmeticFunction hiding log
open GapTwo.Lift GapTwo.Moments
noncomputable section

theorem account_nonneg (m n : ℕ) {t : ℝ} (a : 0 ≤ t) : 0 ≤ account m t n :=
  sum_nonneg (fun i _ => div_nonneg (positive_penalty a m (i+1)) (Nat.cast_nonneg _))

theorem chain {d t : ℝ} {m n : ℕ} (a : 0 ≤ t) (h : d < 0.34325 * account m t n) :
    ∀ᶠ X : ℕ in atTop, d * resolution X < debt m (t/Drift.scale X) X / gain m := by
  obtain ⟨c,f,g⟩ : ∃ c : ℝ, c < 0.34325 ∧ d < c * account m t n := by
    rcases (account_nonneg m n a).eq_or_lt with e|p
    · rw [← e,mul_zero] at h
      exact ⟨0,by norm_num,by rwa [zero_mul]⟩
    obtain ⟨c,u,v⟩ := exists_between ((div_lt_iff₀ p).mpr h)
    exact ⟨c,v,(div_lt_iff₀ p).mp u⟩
  have b := ((((tendsto_const_nhds (x:=t)).div_atTop Drift.scale_limit).const_mul 2).const_add 1).mul_const d
  rw [mul_zero,add_zero,one_mul] at b
  filter_upwards [finite_chain f a m n,b.eventually (gt_mem_nhds g),eventually_gt_atTop 1,
    Drift.scale_limit.eventually (eventually_gt_atTop 0)] with X u v x l
  have w : 0 < resolution X := div_pos (Moving.positive x) l
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ 1+2*(t/Drift.scale X) by positivity)
  rw [←mul_assoc]
  exact (mul_lt_mul_of_pos_right v w).trans_le u

theorem closed_chain {d t C : ℝ} {m : ℕ} (a : 0 ≤ t) (s : HasSum (fee m t) C)
    (h : d < 0.34325 * C) :
    ∀ᶠ X : ℕ in atTop, d * resolution X < debt m (t/Drift.scale X) X / gain m := by
  obtain ⟨n,l⟩ := ((s.tendsto_sum_nat.const_mul 0.34325).eventually (lt_mem_nhds h)).exists
  exact chain (n:=n) a l

#print axioms chain
#print axioms closed_chain
end
end GapTwo.Chen
