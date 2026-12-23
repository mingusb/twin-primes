import ClumpRule

namespace GapTwo.Quartic
open Strip Strip.Survivor Finset Filter Real Classical
open ArithmeticFunction hiding log
open scoped Topology
open Strip.Survivor.Ordinary
open Strip.Triple (Y yp yl y_top)
open Wu2004MeanValue MathlibNt.SieveTheory.LinearSieve
open GapTwo.Screen
open GapTwo.Linear (rad baseSet kept)
open Strip.Triple (atLog)
noncomputable section

variable {a k l : ℝ} {X : ℕ}

theorem log_chord (p : 0 < a) (q : a ≤ 1) :
    1.62186 * a < 4 * log ((4+a)/2-1) := by
  let y : ℝ := (4+a)/2-1
  have u : 0 < y := by unfold y;linarith
  have d := log_le_sub_one_of_pos (div_pos (by norm_num : (0:ℝ)<3/2) u)
  have e := log_le_sub_one_of_pos (div_pos zero_lt_one u)
  rw [log_div (by norm_num) u.ne',log_div (by norm_num) (by norm_num)] at d
  rw [log_div one_ne_zero u.ne',log_one] at e
  have t : a * ((3/2)/y - 1) + (1-a) * (1/y - 1) = 0 := by
    field_simp
    unfold y
    ring
  change 1.62186 * a < 4 * log y
  linarith only [t,mul_le_mul_of_nonneg_left d p.le,
    mul_le_mul_of_nonneg_left e (sub_nonneg.mpr q),mul_lt_mul_of_pos_right log_three_gt_d9 p,
    mul_lt_mul_of_pos_right log_two_lt_d9 p,p]

theorem kept_lower (p : 0 < a) (q : a ≤ 1) :
    ∀ᶠ X : ℕ in atTop, 1.62186 * a * forecast X < (kept X (4+a)).card := by
  have w : 1.62186 * a < Linear.creditReal (4+a) (1/2) := by
    rw [Linear.stated_real (by linarith) (by linarith)]
    exact log_chord p q
  filter_upwards [Linear.threshold_real (by linarith) w,eventually_gt_atTop 1] with X g x
  exact (lt_div_iff₀ (Moving.positive x)).mp g

theorem nested (X : ℕ) (b : 0 < k) (u : k ≤ l) :
    baseSet X l ⊆ baseSet X k := by
  have y : rad X l ≤ rad X k := rpow_le_rpow_of_exponent_le (yp X).le
    (one_div_le_one_div_of_le b u)
  intro p m
  obtain ⟨i,e,r⟩ := (Barrier.head_iff (Chen.ep _ _).le).mp m
  exact (Barrier.head_iff (Chen.ep _ _).le).mpr ⟨i,e.trans y,r⟩

theorem include_rough (X : ℕ) (b : 0 < k) (u : k ≤ l) :
    kept X k ⊆ kept X l := by
  intro p i
  obtain ⟨j,a⟩ := mem_filter.mp i
  exact mem_filter.mpr ⟨j,Nat.Coprime.of_dvd_right
    (prod_dvd_prod_of_subset _ _ _ (nested X b u)) a⟩

theorem retain_all (x : 4 ≤ X) (g : 2 ≤ k) :
    (kept X k).filter (fun p => (p+2).Prime) = Soft.twins X :=
  Screen.retain ((nested X (by norm_num : (0:ℝ)<2) g).trans (by
    simpa only [panel,baseSet,edge,rad,Nat.cast_ofNat] using Ladder.within x (by decide : 2 ≤ 2)))

#print axioms log_chord
#print axioms kept_lower
#print axioms nested
#print axioms include_rough
#print axioms retain_all
end
end GapTwo.Quartic
