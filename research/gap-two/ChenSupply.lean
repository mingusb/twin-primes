import ChenCount

namespace GapTwo.Chen
open Strip Strip.Survivor Finset Filter Real Classical
open Strip.Triple
open ArithmeticFunction hiding log
noncomputable section

theorem after_medium (k : ℕ) : ∀ᶠ X : ℕ in atTop,
    2.65072 * forecast X * volume k X ≤
      2 * ((group k X).card:ℝ) - totalHits k X + 0.000002 * forecast X := by
  filter_upwards [initial,bill_medium,Pool.short k,separate k,eventually_gt_atTop 1,
    total_error k (by norm_num : (0:ℝ) < 0.000001)] with X a b j s x err
  have t := err (medium X) (fun _ m => (band_mem.mp m).1)
  have e := mul_le_mul_of_nonneg_left t (by norm_num : (0:ℝ) ≤ 2)
  rw [←mul_assoc,show (2:ℝ)*0.000001=0.000002 by norm_num] at e
  refine le_trans ?_ (add_le_add le_rfl e)
  rw [volume,Finset.mul_sum,group,card_biUnion s,Nat.cast_sum,Finset.mul_sum,totalHits,
    ←sum_sub_distrib,Finset.mul_sum,←sum_add_distrib]
  apply sum_le_sum
  intro Q m
  obtain ⟨u,o,_⟩ := Pool.good m
  have v : small Q X := (j Q m).1
  have n : 0 ≤ ∑ q ∈ medium X, bill X (Q*q) := sum_nonneg (fun _ _ => bill_pos _ _)
  have i := inside (by norm_num : (0.00002:ℝ) ≤ 0.1) (by omega) o v
  have c : 0 ≤ price Q := (by positivity : (0:ℝ) ≤ 1/Q).trans
    (price_ge ((good X 0.1).sub i) u)
  linarith only [a Q u o v,b Q u o v,n,mul_le_mul_of_nonneg_right saved
    (mul_nonneg (Moving.positive x).le c)]

theorem before_scale (k : ℕ) : ∀ᶠ X : ℕ in atTop,
    (0.34325 * volume k X - 0.000002) * forecast X ≤ ((duo k X).card:ℝ) := by
  filter_upwards [after_medium k,chen_inequality k,switched (covered k),square_bill] with X a b c d
  linarith only [a,b,c,d]

theorem weight_floor (k : ℕ) : ∀ᶠ X : ℕ in atTop,
    (Drift.scale X/4)^k ≤ (k:ℝ)^k * volume k X := by
  filter_upwards [Pool.rich k] with X g
  exact g.trans (mul_le_mul_of_nonneg_left
    (sum_le_sum (fun _ m => price_ge (goodQ m) (Pool.good m).1)) (by positivity))

/-- For every fixed k, the two columns with k+1 and k+2 factors have
positive mass at the indicated scale in *every* sufficiently late dyadic
interval. The case k=0 permits a prime or a product of two primes. -/
theorem supply (k : ℕ) : ∀ᶠ X : ℕ in atTop,
    0.343248 * Drift.scale X ^ k * forecast X ≤ (4*(k:ℝ))^k * (duo k X).card := by
  filter_upwards [before_scale k,weight_floor k,Drift.scale_limit.eventually
    (eventually_ge_atTop (4*(k:ℝ))),eventually_gt_atTop 1] with X a b c x
  have j : (k:ℝ)^k ≤ (Drift.scale X/4)^k :=
    pow_le_pow_left₀ (Nat.cast_nonneg _) (by linarith only [c]) k
  have t : 0.343248 * (Drift.scale X/4)^k ≤ (k:ℝ)^k * (0.34325 * volume k X - 0.000002) := by
    linarith only [b,j,show (0:ℝ) ≤ (k:ℝ)^k by positivity]
  have f : 0.343248 * (Drift.scale X/4)^k * forecast X ≤ (k:ℝ)^k * (duo k X).card := by
    refine (mul_le_mul_of_nonneg_right t (Moving.positive x).le).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left a (by positivity)
  rw [div_pow,←mul_div_assoc,div_mul_eq_mul_div,div_le_iff₀ (by positivity)] at f
  rw [mul_pow]
  linarith only [f]

theorem chen : ∀ᶠ X : ℕ in atTop, 0.343248 * forecast X ≤ ((duo 0 X).card:ℝ) := by
  simpa only [pow_zero,mul_one,one_mul] using supply 0

#print axioms after_medium
#print axioms before_scale
#print axioms supply
#print axioms chen
end
end GapTwo.Chen
