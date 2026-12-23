module
public import PoolVolume

@[expose] public section


namespace GapTwo.Pool
open Strip Filter Finset Real Classical
noncomputable section

theorem switched {k : ℕ} (p : 0 < k) : ∀ᶠ X : ℕ in atTop,
    ((spill k X).card:ℝ) ≤ (0.672 * mass k X + 1) * forecast X := by
  filter_upwards [Switch.combine (prepared k) (controlled p) (cover k),
    Switch.prime_volume (by norm_num : (0:ℝ) < 0.01) (prepared k),volume k,
    eventually_gt_atTop 1] with X h u d x
  have lx := Real.log_pos (by exact_mod_cast x : 1 < (X:ℝ))
  have c := positive_c₂
  have i := u.trans (mul_le_mul_of_nonneg_left d (by positivity))
  refine h.trans ((add_le_add (mul_le_mul_of_nonneg_left i (by positivity :
    0 ≤ 16 * (2*c₂) / log X)) (le_refl _)).trans_eq ?_)
  unfold forecast
  ring

theorem portion {k : ℕ} (p : 0 < k) : ∀ᶠ X : ℕ in atTop,
    (0.328 * mass k X - 2) * forecast X ≤ ((survivors k X).card:ℝ) := by
  filter_upwards [lower k,switched p,remainder p] with X t r u
  linarith only [t,r,u]

theorem abundant {k : ℕ} (p : 0 < k) : ∀ᶠ X : ℕ in atTop,
    (0.328 * (Drift.scale X/4)^k - 2 * (k:ℝ)^k) * forecast X ≤
      (k:ℝ)^k * (survivors k X).card := by
  filter_upwards [portion p, rich k,eventually_gt_atTop 1] with X a b x
  have v := mul_le_mul_of_nonneg_right b (Moving.positive x).le
  linarith only [v, mul_le_mul_of_nonneg_left a (by positivity : 0 ≤ (k:ℝ)^k)]

theorem eligible : ∀ᶠ X : ℕ in atTop,
    (Drift.scale X)^2 * forecast X ≤ 200 * (survivors 2 X).card := by
  filter_upwards [abundant (by norm_num : 0 < 2),eventually_gt_atTop 1,
    Drift.scale_limit.eventually (eventually_ge_atTop 128)] with X t x l
  norm_num at t
  have b : 0.02 * Drift.scale X ^ 2 ≤ 0.328 * (Drift.scale X / 4)^2 - 2*2^2 := by
    nlinarith
  linarith only [t,mul_le_mul_of_nonneg_right b (Moving.positive x).le]

#print axioms switched
#print axioms abundant
#print axioms eligible
end
end GapTwo.Pool
