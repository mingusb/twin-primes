import ClumpTrade

namespace GapTwo.Clump
open Strip Strip.Survivor Finset Filter Real Classical
open ArithmeticFunction hiding log
open scoped Topology
open Strip.Survivor.Ordinary
open Strip.Triple (Y yp yl y_top)
open Wu2004MeanValue MathlibNt.SieveTheory.LinearSieve
open GapTwo.Screen
noncomputable section

open GapTwo.Linear (component)
theorem alone : Valid 0 0.22252 0.62349 := by norm_num [Valid]
theorem joint : Valid 0.445 0.62345 0.52447 := by norm_num [Valid]

theorem allowance :
    ∀ᶠ X : ℕ in atTop, ∀ y z : ℝ, y ≤ component X 3 1 → z ≤ component X 3 2 →
       (y - 0.131521) / 1.22252 * forecast X < (Soft.twins X).card ∧
       (y + 0.445*z + 1.23445) / 2.06845 * forecast X < (Soft.twins X).card := by
  filter_upwards [apply_bound,eventually_gt_atTop 1] with X t x y z i j
  have p := (Moving.positive x).le
  constructor
  · refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right ?_ p) (t _ _ _ alone)
    norm_num [gain,signal,adjustment]
    linarith only [i]
  · refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right ?_ p) (t _ _ _ joint)
    norm_num [gain,signal,adjustment]
    linarith only [i,j]

theorem two_suffice (t : ∀ N : ℕ, ∃ X ≥ N, -1.23445 ≤ signal X 0.445) :
    Shared.Goal := by
  apply general_goal (w:=fun _ => 0.445) (a:=fun _ => 0.62345) (b:=fun _ => 0.52447)
  intro n
  obtain ⟨X,x,h⟩ := t n
  exact ⟨X,x,joint,le_trans (by norm_num [adjustment]) h⟩

theorem single_suffices (t : ∀ N : ℕ, ∃ X ≥ N, 0.131521 ≤ component X 3 1) :
    Shared.Goal := by
  apply general_goal (w:=fun _ => 0) (a:=fun _ => 0.22252) (b:=fun _ => 0.62349)
  intro n
  obtain ⟨X,x,h⟩ := t n
  refine ⟨X,x,alone,?_⟩
  simp only [signal,zero_mul,add_zero]
  exact le_trans (by norm_num [adjustment]) h

theorem improved :
    ∀ᶠ X : ℕ in atTop, -0.73 ≤ component X 3 1 → -0.73 ≤ component X 3 2 →
      0.08682 * forecast X < (Soft.twins X).card := by
  filter_upwards [allowance,eventually_gt_atTop 1] with X t x a b
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (by norm_num) (Moving.positive x).le)
    (t _ _ a b).2

theorem relaxed :
    ∀ᶠ X : ℕ in atTop, -0.854 ≤ component X 3 1 → -0.854 ≤ component X 3 2 →
      0.000203 * forecast X < (Soft.twins X).card := by
  filter_upwards [allowance,eventually_gt_atTop 1] with X t x a b
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (by norm_num) (Moving.positive x).le)
    (t _ _ a b).2

#print axioms alone
#print axioms joint
#print axioms allowance
#print axioms two_suffice
#print axioms single_suffices
#print axioms improved
#print axioms relaxed
end
end GapTwo.Clump
