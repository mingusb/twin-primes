import MirrorBridge

namespace GapTwo.Mirror
open Strip Strip.Survivor Finset Filter Real Classical
open ArithmeticFunction hiding log
open scoped Topology
open MathlibNt.SieveTheory.BombieriVinogradov
open AnalyticNumberTheory.Sieve (unitResidues)
open MathlibNt.SieveTheory.LiuWeight AnalyticNumberTheory.LargeSieve.PanPrincipal
noncomputable section

/-- A common baseline may depend arbitrarily on the cutoff and interval.
It cancels before the theorem is used. -/
def inputs (D X j : ℕ) (base lower upper : ℝ) : Prop :=
  lower * forecast X ≤ (log X)^j * (funds D X - base) ∧
  (log X)^j * (longBill D X - base) ≤ upper * forecast X

theorem subtract {D X j : ℕ} {base lower upper : ℝ} (v : inputs D X j base lower upper) :
    (lower-upper) * forecast X ≤ (log X)^j * surplus D X := by
  rw [surplus]
  linarith only [v.1,v.2]

theorem worksheet {θ lower upper target : ℝ} (t : 0 ≤ θ) (s : θ < 1/2) (j : ℕ)
    (g : upper < lower - target) :
    ∀ᶠ X : ℕ in atTop, ∀ D : ℕ, (D:ℝ) ≤ (X:ℝ)^θ →
      ∀ base, inputs D X j base lower upper →
      target * forecast X < (log X)^j * (Soft.twins X).card := by
  filter_upwards [exact_exchange t s j (by linarith : target < lower - upper)]
    with X h D d _ v
  exact (h D d).1 (subtract v)

theorem hundredth (j : ℕ) :
    ∀ᶠ X : ℕ in atTop, ∀ D : ℕ, (D:ℝ) ≤ (X:ℝ)^(0.49:ℝ) →
      ∀ base, inputs D X j base 1 0.99 →
      0.0099 * forecast X < (log X)^j * (Soft.twins X).card :=
  worksheet (by norm_num) (by norm_num) j (by norm_num)

theorem overshoot {θ : ℝ} (t : 0 ≤ θ) (s : θ < 1/2) (j : ℕ) {a : ℝ} (h : 0 < a) :
    ∀ᶠ X : ℕ in atTop, ∀ D : ℕ, (D:ℝ) ≤ (X:ℝ)^θ →
      (log X)^j * (longBill D X - funds D X) < a * forecast X := by
  filter_upwards [below t s j (half_pos h),eventually_gt_atTop 1] with X g x D d
  have r := (abs_le.mp (show |(log X)^j * (surplus D X - (Soft.twins X).card)| ≤
      (a/2)*forecast X by rw [abs_mul,abs_of_nonneg (pow_nonneg (log_natCast_nonneg X) j)]
                          exact g D d)).1
  have w := mul_nonneg (pow_nonneg (log_natCast_nonneg X) j)
    (Nat.cast_nonneg (α := ℝ) (Soft.twins X).card)
  rw [surplus] at r
  linarith only [w,r,mul_pos h (Moving.positive x)]

#print axioms worksheet
#print axioms hundredth
#print axioms overshoot
end
end GapTwo.Mirror
