import ProfileSaving

namespace GapTwo.Profile
open Strip Strip.Survivor Finset Filter Real Classical
open GapTwo.Chen GapTwo.Moments GapTwo.Lift
open ArithmeticFunction hiding log
open scoped Topology
noncomputable section

theorem reserved_price {a : ℝ} (p : 0 < a) {m : ℕ} (hm : 0 < m) :
    ∀ᶠ X : ℕ in atTop, ∀ R ⊆ primes X,
    (∑ i ∈ range (depth X), (trimmed X m i:ℝ)*charge m (a/Drift.scale X) (assign m i)) +
    (∑ q ∈ R, charge m (a/Drift.scale X) (carry X q)) < 0.34325 * full m a * resolution X := by
  have h : 0 < credit m a := by
    have v := fee_pos p m 1
    unfold credit
    positivity
  filter_upwards [reserve_tail p h m,
    Drift.scale_limit.eventually (eventually_gt_atTop a),
    goes.eventually (eventually_gt_atTop (m+2)),depth_small,eventually_gt_atTop 1,ordered (m+1)]
    with X b l s y x j
  intro R v
  let r := a/Drift.scale X
  have u := p.trans l
  have g := small_price p hm u x ((div_le_one u).mpr l.le)
    (by omega) y
  have z : request X (m+1) ≤ request X (m+2) := j
  have k := adjust s (fun i => charge m r (assign m i)) z
  have o := (Nat.le_ceil (target X (m+1)))
  have w := mul_le_mul_of_nonneg_right o (charge_bounds (show 0 ≤ r by unfold r;positivity)
    m (show 0 < assign m (m+2) by unfold assign;split <;> omega)).1
  change target X (m+1)*charge m (a/Drift.scale X) (assign m (m+2)) ≤
    (request X (m+1):ℝ) * charge m r (assign m (m+2)) at w
  rw [saved u] at w
  have t := b R v
  unfold r at *
  linarith only [w,g,k,t]

theorem at_endpoint {a : ℝ} (p : 0 < a) (d : ℕ) :
    ∀ᶠ X : ℕ in atTop,
    -extrapolate (sample X (witness X (2*d+1))) (2*d+1) (a/Drift.scale X) <
    0.34325 * full (2*d+1) a * resolution X := by
  let m := 2*d+1
  filter_upwards [trimmed_valid m,reserved_price p (by unfold m; omega : 0 < m)] with X v h
  obtain ⟨R,e⟩ := v
  rw [shortfall,e.formula]
  exact h R e.subset

theorem exact_cutoff {a b : ℝ} (p : 0 < a) (d : ℕ) :
    b ∈ allowances (2*d+1) a ↔ b < 0.34325 * full (2*d+1) a := by
  refine ⟨?_,fun u _ w _ => common_bound w d p u⟩
  intro h
  have g := h _ (witness_supply (2*d+1)) (close (2*d+1))
  obtain ⟨X,⟨⟨v,t⟩,e⟩,x⟩ := (((g.and (at_endpoint p d)).and
    (trimmed_valid (2*d+1))).and (long.eventually (eventually_gt_atTop 0))).exists
  rw [omitted,empty_first (by omega) e,Nat.cast_zero,zero_sub] at v
  exact lt_of_mul_lt_mul_right (v.trans t) x.le

theorem limit_from_below {a : ℝ} (p : 0 < a) (d : ℕ) :
    Tendsto (fun X => -extrapolate (sample X (witness X (2*d+1))) (2*d+1)
      (a/Drift.scale X) / resolution X) atTop (𝓝 (0.34325 * full (2*d+1) a)) := by
  apply tendsto_order.mpr
  constructor
  · intro b h
    filter_upwards [common_bound (witness_supply (2*d+1)) d p h,trimmed_valid (2*d+1),
      long.eventually (eventually_gt_atTop 0)] with X e g x
    rw [omitted,empty_first (by omega) g,Nat.cast_zero,zero_sub] at e
    exact (lt_div_iff₀ x).mpr e
  intro b h
  filter_upwards [at_endpoint p d,long.eventually (eventually_gt_atTop 0)] with X u t
  exact ((div_lt_iff₀ t).mpr u).trans h

theorem first_failure :
    ∀ᶠ X : ℕ in atTop, bin X (witness X 1) 0 = 0 ∧
      0 < extrapolate (sample X (witness X 1)) 1 (ratioRate X) + 0.019684675945 * resolution X := by
  filter_upwards [at_endpoint (show (0:ℝ)<1/2 by norm_num) 0,trimmed_valid 1,
    long.eventually (eventually_gt_atTop 0)] with X u e t
  rw [ratioRate,←div_div]
  have h := u.trans (mul_lt_mul_of_pos_right first_band.2 t)
  exact ⟨empty_first (by omega) e,by rw [add_comm];exact neg_lt_iff_pos_add.mp h⟩

#print axioms reserved_price
#print axioms at_endpoint
#print axioms exact_cutoff
#print axioms limit_from_below
#print axioms first_failure
end
end GapTwo.Profile
