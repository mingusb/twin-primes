import LiftObstruction

namespace GapTwo.Lift
open Strip Finset Filter Real Classical
open GapTwo.Moments
noncomputable section

def floorCost (m : ℕ) := 0.08 / ((4*((m:ℝ)+1))^(m+1) * (capacity m:ℝ))

theorem floor_pos (m : ℕ) : 0 < floorCost m := by
  unfold floorCost capacity
  positivity

theorem scaled_floor {X m : ℕ} (l : 0 < Drift.scale X)
    (b : ratioRate X ≤ 1)
    (p : 0.32 * Drift.scale X ^ (m+1) * forecast X ≤
      (4*((m+1:ℕ):ℝ))^(m+1) * (Pool.survivors (m+1) X).card) :
    floorCost m * forecast X / (Drift.scale X)^2 ≤ debt m (ratioRate X) X / gain m := by
  have g : 0 < gain m := zero_lt_one.trans_le (gain_ge _)
  have u : 0 < ratioRate X := by unfold ratioRate;positivity
  have h := div_le_div_of_nonneg_right (debt_floor (m:=m) (X:=X) u.le b) g.le
  refine le_trans ?_ h
  rw [show residual m (m+1) = gain m / 2^tri m from (eq_div_iff (by positivity)).mpr (lead m)]
  rw [floorCost,capacity,Nat.cast_pow,Nat.cast_ofNat,tri,pow_add (2:ℝ) (tri m) (m+1),ratioRate,
    pow_add _ (m+1) 2,div_pow,one_pow,mul_pow (2:ℝ) (Drift.scale X)]
  push_cast at p
  field_simp
  linarith only [p]

theorem persistent (d : ℕ) : ∀ᶠ X : ℕ in atTop,
    floorCost (2*d+1) * forecast X / (Drift.scale X)^2 ≤
    ((Soft.twins X).card:ℝ) - estimate (2*d+1) (ratioRate X) X := by
  filter_upwards [supply (show 0 < 2*d+1+1 by omega),rate_small,
    Drift.scale_limit.eventually (eventually_gt_atTop 0)] with X p b l
  rw [difference]
  exact scaled_floor l b.2 p

theorem grows (d : ℕ) {s A : ℝ} (h : s < 1) (a : 0 < A) :
    ∀ᶠ X : ℕ in atTop, A * (X:ℝ)^s <
    ((Soft.twins X).card:ℝ) - estimate (2*d+1) (ratioRate X) X := by
  have p := floor_pos (2*d+1)
  filter_upwards [persistent d,hurdle_gt_power h
    (show 0 < A/(6400*floorCost (2*d+1)) by positivity)] with X u v
  refine lt_of_lt_of_le ?_ u
  rw [div_mul_eq_mul_div,div_lt_iff₀ (by positivity)] at v
  rw [hurdle] at v
  convert v using 1
  ring

theorem bounded_steps (n : ℕ) {s A : ℝ} (h : s < 1) (a : 0 < A) :
    ∀ᶠ X : ℕ in atTop, ∀ d : ℕ, d ≤ n →
      A * (X:ℝ)^s < ((Soft.twins X).card:ℝ) - estimate (2*d+1) (ratioRate X) X := by
  filter_upwards [grows n h a,rate_small] with X g t
  exact fun d l => g.trans_le (sub_le_sub_left (monotone t.1.le X l) _)

theorem pass_cost (n : ℕ) {s A : ℝ} (h : s < 1) (a : 0 < A) :
    ∀ᶠ X : ℕ in atTop, ∀ d : ℕ, d ≤ n → 0 < estimate (2*d+1) (ratioRate X) X →
      A * (X:ℝ)^s < ((Soft.twins X).card:ℝ) := by
  filter_upwards [bounded_steps n h a] with X g
  exact fun d l v => (g d l).trans (sub_lt_self _ v)

#print axioms persistent
#print axioms grows
#print axioms bounded_steps
#print axioms pass_cost
end
end GapTwo.Lift
