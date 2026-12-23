import LiftSpreadFloor

/-! Strict improvement for the true prime starts, at a fixed
positive rate. The vanishing paper rate has different quantifiers. -/
namespace GapTwo.Lift
open Strip Finset Filter Real Classical
open GapTwo.Moments
noncomputable section

theorem rare_small {r : ℝ} (a : 0 < r) (b : r ≤ 1) {m K : ℕ} (l : m ≤ K)
    {c : ℝ} (p : 0 < c) : ∀ᶠ X : ℕ in atTop,
    ((Tail.few X (K+1)).card:ℝ) < c * diffMass m X r := by
  let V := priceSpread m (K+1) r
  let A := 4.04 / (K.factorial:ℝ)
  let B := (4*((K+1:ℕ):ℝ))^(K+1)
  have y : 0 < V := by unfold V priceSpread; have := lead_pos m;positivity
  have w : 0 < B := by unfold B;positivity
  filter_upwards [Ford.relative K,supply (by omega : 0 < K+1),
    Drift.scale_limit.eventually (eventually_gt_atTop (A*B/(0.32*c*V))),
    Drift.scale_limit.eventually (eventually_gt_atTop 0),
    eventually_gt_atTop 1] with X h s t g x
  have z := Moving.positive x
  have d := mul_le_mul_of_nonneg_left
    (spread_floor a.le b (show m+1 ≤ K+1 by omega) X) p.le
  apply h.trans_lt
  apply lt_of_lt_of_le _ d
  rw [div_lt_iff₀ (by positivity)] at t
  have e := mul_lt_mul_of_pos_right t (show 0 < forecast X * (Drift.scale X)^K by positivity)
  rw [pow_succ] at s
  have i := mul_le_mul_of_nonneg_right s (show 0 ≤ c*V by positivity)
  apply lt_of_mul_lt_mul_left _ w.le
  unfold A B V at *
  linarith only [i,e]

theorem thin_spread {r : ℝ} (a : 0 < r) (b : r ≤ 1) {m K : ℕ} (l : m ≤ K) :
    ∀ᶠ X : ℕ in atTop, diffMass m X (r/2) < node K * diffMass m X r := by
  filter_upwards [rare_small a b l (half_pos (node_pos K))] with X h
  have v := spread_low a.le b m K X
  rw [node_next] at v
  linarith only [v,h]

theorem too_low {r : ℝ} (a : 0 < r) (b : r ≤ 1) {d K : ℕ} (l : 2*d+1 ≤ K) :
    ∀ᶠ X : ℕ in atTop,
      estimate (2*d+1) (r/2/2) X - estimate (2*d+1) (r/2) X <
      node K * (estimate (2*d+1) (r/2) X - estimate (2*d+1) r X) := by
  filter_upwards [thin_spread a b l] with X h
  rw [step_sum,step_sum,←mul_div_assoc]
  exact div_lt_div_of_pos_right h (zero_lt_one.trans_le (gain_ge _))

theorem move {a b c x y z : ℝ} (v : a < 1) (w : b < 1) (t : c < 1)
    (g : c < a) (u : z-y < b*(y-x)) : blend a b x y z < blend b c x y z := by
  rw [blend,blend,div_lt_div_iff₀ (mul_pos (sub_pos.mpr v) (sub_pos.mpr w))
    (mul_pos (sub_pos.mpr w) (sub_pos.mpr t))]
  have p := mul_pos (mul_pos (sub_pos.mpr g) (sub_pos.mpr w)) (sub_pos.mpr u)
  linarith only [p]

theorem strict_gain {r : ℝ} (a : 0 < r) (b : r ≤ 1) (d : ℕ) :
    ∀ᶠ X : ℕ in atTop, estimate (2*(d+1)+1) r X < adaptive d (2*d+3) X r ∧
       adaptive d (2*d+3) X r ≤ ((Soft.twins X).card:ℝ) := by
  filter_upwards [too_low a b (show 2*d+1 ≤ 2*d+3 by omega)] with X t
  refine ⟨?_,valid a.le (by omega) d X⟩
  rw [←ordinary,adaptive,adaptive]
  apply move (node_lt (by omega)) (node_lt (by omega)) (node_lt (by omega)) _ t
  rw [node_next (2*d+3),node_next (2*d+2)]
  linarith only [node_pos (2*d+2)]

#print axioms rare_small
#print axioms too_low
#print axioms strict_gain
end
end GapTwo.Lift
