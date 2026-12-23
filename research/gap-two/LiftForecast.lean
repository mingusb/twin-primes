import LiftMass

/-! Two ways to pay for the remaining composites at the original rate.
The first estimate holds simultaneously for every depth. The second
allows the threshold in X to depend on a chosen, fixed depth. -/
namespace GapTwo.Lift
open Strip Filter Finset Real Classical
open GapTwo.Moments
noncomputable section

def uniformCost (m : ℕ) := (11:ℝ)/denom m
def fixedCost (m : ℕ) :=
  4.04 * (2.719 / (2*((m:ℝ)+1)))^(m+1) / gain m

theorem cost {X d : ℕ} {c B : ℝ} (l : 0 < Drift.scale X) (p : 1 ≤ 2*c)
    (h : Soft.mass (c/Drift.scale X) X ≤ B * forecast X) :
    ((Soft.twins X).card:ℝ) - estimate (2*d+1) (ratioRate X) X ≤
    B / ((2*c)^(2*d+2)*gain (2*d+1)) * forecast X := by
  have t : 0 < c := by linarith
  have z := zero_lt_one.trans_le (gain_ge (2*d+1))
  have a := comparison (by unfold ratioRate;positivity : 0 ≤ ratioRate X) p (2*d+1) X
  rw [show 2*c*ratioRate X = c/Drift.scale X by unfold ratioRate;ring] at a
  rw [difference,div_mul_eq_mul_div,←div_div]
  exact div_le_div_of_nonneg_right ((le_div_iff₀' (by positivity)).mpr (a.trans h)) z.le

theorem uniform : ∀ᶠ X : ℕ in atTop, ∀ d : ℕ,
    ((Soft.twins X).card:ℝ) - estimate (2*d+1) (ratioRate X) X ≤
    uniformCost (2*d+1) * forecast X := by
  filter_upwards [Drift.scale_limit.eventually (eventually_gt_atTop 0),
    mass_relative zero_le_one (by norm_num : (0:ℝ)<0.01),eventually_gt_atTop 1] with X l g x
  intro d
  have z : 4.04 * exp 1 + 0.01 ≤ 11 := by linarith only [Real.exp_one_lt_d9]
  have h := cost (d:=d) l (by norm_num : (1:ℝ) ≤ 2*1)
    (g.trans (mul_le_mul_of_nonneg_right z (Moving.positive x).le))
  simpa only [mul_one,uniformCost,denom] using h

theorem fixed (d : ℕ) : ∀ᶠ X : ℕ in atTop,
    ((Soft.twins X).card:ℝ) - estimate (2*d+1) (ratioRate X) X ≤
    fixedCost (2*d+1) * forecast X := by
  let m := 2*d+1
  let c := (m:ℝ)+1
  have p : 1 ≤ 2*c := by unfold c;linarith only [Nat.cast_nonneg (α:=ℝ) m]
  have s : exp c < 2.719^(m+1) := by
    rw [show c = ((m+1:ℕ):ℝ)*1 by simp [c],Real.exp_nat_mul]
    exact pow_lt_pow_left₀ (by linarith only [Real.exp_one_lt_d9]) (exp_pos 1).le (by omega)
  have b := mul_lt_mul_of_pos_left s (by norm_num : (0:ℝ)<4.04)
  filter_upwards [Drift.scale_limit.eventually (eventually_gt_atTop 0),
    mass_relative (show 0 ≤ c by linarith) (sub_pos.mpr b)] with X l g
  rw [add_sub_cancel] at g
  refine (cost (d:=d) l p g).trans_eq ?_
  rw [fixedCost,div_pow,←div_div,←mul_div_assoc]

theorem cost_targets :
    fixedCost 3 < 0.00257 ∧ fixedCost 5 < 0.000000057 ∧
    fixedCost 7 < 0.000000000000037 ∧ fixedCost 9 < 0.0000000000000000000009 := by
  norm_num [fixedCost,gain]

#print axioms uniform
#print axioms fixed
#print axioms cost_targets
end
end GapTwo.Lift
