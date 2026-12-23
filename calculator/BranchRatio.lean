import BranchMask

namespace Calculator.Branch
open Real Finset Filter
noncomputable section
set_option maxHeartbeats 650000
set_option maxRecDepth 4600

theorem Mask.ratio {h g d : ℕ → ℝ} (c : Mask h g d) (t : Tree) :
    live d t.all * t.net h ≤ t.net g := by
  have m : live d t.all ≤ live d t.base :=
    (lower_cut c.loss _ _).trans (lower_cut c.loss _ _)
  have ex : live d t.all * exits t.upper h true [] t.base ≤
      exits t.upper g true [] t.base :=
    (mul_le_mul_of_nonneg_right m (positive _ c.newval ..)).trans (c.first_exits ..)
  have diff : live d t.all*(live h t.base - live h (t.bridge++t.base)) ≤
      live g t.base - live g (t.bridge++t.base) := by
    rw [live_append h,live_append g,← one_sub_mul,← one_sub_mul,← mul_left_comm]
    exact mul_le_mul (sub_le_sub_left (c.down _) _)
      ((mul_le_mul_of_nonneg_right m (live_good c.newval _).1).trans (c.paid _))
      (mul_nonneg (live_good c.loss _).1 (live_good c.newval _).1)
      (sub_nonneg.mpr (live_good c.old _).2)
  rw [t.slack h,t.slack g,mul_add,mul_add,mul_add]
  exact add_le_add (add_le_add (add_le_add (c.paid _) ex) diff) (c.later ..)

/-- On odd primes this is 1/φ(p). -/
def density (p : ℕ) : ℝ := if 2 < p then 1/((p:ℝ)-1) else 0
def primeMean (m p : ℕ) : ℝ := if p ∣ m then 0 else density p
def miss (m p : ℕ) : ℝ := if p ∣ m then density p else 0

theorem density_good : Good density := by
  intro p
  unfold density
  split
  · rename_i h
    have hn : 2 < (p:ℝ) := by exact_mod_cast h
    exact ⟨by exact div_nonneg (by norm_num) (by linarith),
      div_le_one_of_le₀ (by linarith) (by linarith)⟩
  · norm_num

theorem remove (m : ℕ) : Mask (primeMean m) density (miss m) where
  old := density_good
  newval p := by unfold primeMean; split; norm_num; exact density_good p
  loss p := by unfold miss; split; exact density_good p; norm_num
  keep p := by unfold primeMean; split; exact (density_good p).1; exact le_rfl
  gone p := by unfold primeMean miss; split <;> simp

theorem Tree.coprime (t : Tree) (m : ℕ) :
    live (miss m) t.all * t.net (primeMean m) ≤ t.net density :=
  (remove m).ratio t

#print axioms Mask.ratio
#print axioms Tree.coprime
end
end Calculator.Branch
