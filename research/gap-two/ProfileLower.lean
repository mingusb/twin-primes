import ProfileClass

namespace GapTwo.Profile
open Strip Strip.Survivor Finset Filter Real Classical
open GapTwo.Chen GapTwo.Moments GapTwo.Lift
open ArithmeticFunction hiding log
open scoped Topology
noncomputable section

theorem lower_sum {s : ℕ → ℕ → ℕ} (g : supply s) (d n : ℕ) {t c : ℝ}
    (a : 0 < t) (l : c < 0.34325) :
    ∀ᶠ X : ℕ in atTop,
      c * account (2*d+1) t n * resolution X ≤
        (1+2*(t/Drift.scale X))*omitted X (s X) (2*d+1) (t/Drift.scale X) := by
  let m := 2*d+1
  have q := (eventually_all_finset (range n)).mpr (fun i _ => g (m+1+i) (by omega) c l)
  filter_upwards [q,Drift.scale_limit.eventually (eventually_gt_atTop 0)] with X h u
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (subset_price d (n+1) X (s X) (by positivity : 0 ≤ t/Drift.scale X)) (by positivity))
  refine le_trans ?_ (overlap (by positivity) m n _)
  rw [account,Finset.mul_sum,Finset.sum_mul]
  apply sum_le_sum
  intro i w
  rw [convert_fee u,←Nat.add_assoc (2*d+1+1) i 1]
  exact mul_le_mul_of_nonneg_left (h i w) (positive_penalty (by positivity) m _)

theorem common_bound {s : ℕ → ℕ → ℕ} (g : supply s) (d : ℕ) {t b : ℝ}
    (a : 0 < t) (u : b < 0.34325 * full (2*d+1) t) :
    ∀ᶠ X : ℕ in atTop, b * resolution X < omitted X (s X) (2*d+1) (t/Drift.scale X) := by
  let m := 2*d+1
  obtain ⟨n,h⟩ := (((summation m t).tendsto_sum_nat.const_mul 0.34325).eventually
        (lt_mem_nhds u)).exists
  change b < 0.34325 * account m t n at h
  obtain ⟨c,f,j⟩ : ∃ c : ℝ, c < 0.34325 ∧ b < c * account m t n := by
    rcases (account_nonneg m n a.le).eq_or_lt with e|p
    · rw [← e,mul_zero] at h
      exact ⟨0,by norm_num,by rwa [zero_mul]⟩
    obtain ⟨c,y,v⟩ := exists_between ((div_lt_iff₀ p).mpr h)
    exact ⟨c,v,(div_lt_iff₀ p).mp y⟩
  have r := ((((tendsto_const_nhds (x:=t)).div_atTop Drift.scale_limit).const_mul 2).const_add 1).mul_const b
  rw [mul_zero,add_zero,one_mul] at r
  filter_upwards [lower_sum g d n a f,r.eventually (gt_mem_nhds j),
    long.eventually (eventually_gt_atTop 0),Drift.scale_limit.eventually (eventually_gt_atTop 0)]
    with X w v x y
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ 1+2*(t/Drift.scale X) by positivity)
  rw [←mul_assoc]
  exact (mul_lt_mul_of_pos_right v x).trans_le w

#print axioms lower_sum
#print axioms common_bound
end
end GapTwo.Profile
