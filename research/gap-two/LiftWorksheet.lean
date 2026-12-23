import LiftFactorial

/-! One comparison scale for fixed or varying odd orders. -/
namespace GapTwo.Lift
open Strip Filter Finset Real Classical
open GapTwo.Moments
noncomputable section

def debit (B d : ℕ) :=
  if d = 0 then (0.326:ℝ) else priceAt (min (2*d+2) (B+1)) (2*d+1)

theorem worksheet (B : ℕ) : ∀ᶠ X : ℕ in atTop, ∀ d : ℕ,
    ((Soft.twins X).card:ℝ) - estimate (2*d+1) (ratioRate X) X ≤ debit B d * forecast X := by
  filter_upwards [together (B+1),for_worksheet 0] with X h g
  intro d
  by_cases w : d = 0
  · subst d
    exact g
  rw [debit,if_neg w]
  exact h _ (by omega) (by omega) d (by omega)

theorem worksheet_test (B : ℕ) : ∀ᶠ X : ℕ in atTop, ∀ d : ℕ, ∀ c : ℝ,
    debit B d < c → c * forecast X ≤ ((Soft.twins X).card:ℝ) →
    0 < estimate (2*d+1) (ratioRate X) X := by
  filter_upwards [worksheet B,eventually_gt_atTop 1] with X h x
  intro d c l u
  linarith only [h d,u,mul_lt_mul_of_pos_right l (Moving.positive x)]

theorem two_sides : ∀ᶠ X : ℕ in atTop, ∀ d : ℕ,
    estimate (2*d+1) (ratioRate X) X ≤ ((Soft.twins X).card:ℝ) ∧
    ((Soft.twins X).card:ℝ) ≤ estimate (2*d+1) (ratioRate X) X + debit 127 d * forecast X := by
  filter_upwards [worksheet 127,rate_small] with X h r
  intro d
  exact ⟨sub_nonneg.mp (faithful r.1.le r.2).1,by linarith only [h d]⟩

theorem worksheet_numbers : debit 127 0 = 0.326 ∧
    debit 127 1 < 0.00020549 ∧ debit 127 2 < 3.122 / 10^9 ∧
    debit 127 3 < 1.641 / 10^15 ∧ debit 127 4 < 3.400 / 10^23 := by
  norm_num [debit,priceAt,cover,invfact,Nat.factorial,capacity,tri]

#print axioms worksheet
#print axioms worksheet_test
#print axioms two_sides
#print axioms worksheet_numbers
end
end GapTwo.Lift
