import SlideTable

namespace GapTwo.Slide
open Strip Strip.Survivor Finset Filter Real Classical
open ArithmeticFunction hiding log
open scoped Topology
open Strip.Survivor.Ordinary
open Strip.Triple (Y yp yl y_top)
open Wu2004MeanValue MathlibNt.SieveTheory.LinearSieve
open GapTwo.Screen
open GapTwo.Linear (rad baseSet kept)
open Strip.Triple (atLog)
open GapTwo.Quartic
noncomputable section

def row (a : ℝ) := certified 5 0.0000001 a
def target (a : ℝ) := burden a / row a

theorem worksheet {a : ℕ → ℝ} (m : Motion a) :
    ∀ᶠ X : ℕ in atTop, 0 < crowd (a X) X ∧
      rate (a X) X - target (a X) < (Soft.twins X).card / crowd (a X) X ∧
      ((Soft.twins X).card:ℝ) / crowd (a X) X ≤ rate (a X) X :=
  amplify m (table m (by norm_num : (0:ℝ)<0.0000001) 5)

theorem example_rate :
    5.56987 / 1000000 < target 0.01 ∧ target 0.01 < 5.56988 / 1000000 ∧
    0.00000000858 < (6/1000000) * row 0.01 - burden 0.01 := by
  norm_num [target,row,certified,partialGain,burden,sum_range_succ,max_def]

theorem six (a : ℕ → ℝ) (m : Motion a) :
    ∀ᶠ X : ℕ in atTop, a X = 0.01 → 6/1000000 ≤ rate (a X) X →
      0.00000000858 * forecast X < (Soft.twins X).card := by
  filter_upwards [score m (by norm_num : (0:ℝ)<0.0000001) 5,eventually_gt_atTop 1] with X b x y u
  refine lt_trans ?_ (b _ (by norm_num) u)
  rw [y]
  exact mul_lt_mul_of_pos_right example_rate.2.2 (Moving.positive x)

theorem six_fixed :
    ∀ᶠ X : ℕ in atTop, 6/1000000 ≤ rate 0.01 X →
      0.00000000858 * forecast X < (Soft.twins X).card :=
  (six _ (Quartic.constant (by norm_num : (0:ℝ)<0.01) (by norm_num))).mono
    fun _ b => b rfl

theorem six_suffice (g : ∀ N : ℕ, ∃ X ≥ N, 6/1000000 ≤ rate 0.01 X) : Shared.Goal := by
  apply table_test (Quartic.constant (by norm_num : (0:ℝ)<0.01) (by norm_num))
    (by norm_num : (0:ℝ)<0.0000001) 5
  intro N
  obtain ⟨X,x,t⟩ := g N
  exact ⟨X,x,example_rate.2.1.le.trans ((by norm_num : (5.56988:ℝ)/1000000 ≤ 6/1000000).trans t)⟩

#print axioms worksheet
#print axioms example_rate
#print axioms six
#print axioms six_fixed
#print axioms six_suffice
end
end GapTwo.Slide
