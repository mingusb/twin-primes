import DyadBridge

namespace GapTwo.Moments
open Strip Finset Real Filter Classical
noncomputable section

theorem prefix_barrier (e : ¬ arbitrarily passes) {B : ℝ} (h : 0.326 < B) :
    ∃ C : ℝ, ∀ n : ℕ, ((prefixPairs n).card:ℝ) ≤ C+B*forecast n := by
  obtain ⟨k,z⟩ := eventually_atTop.mp ((if_failure e).and (compare_half (by norm_num) h))
  refine ⟨((2*k+2:ℕ):ℝ),?_⟩
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases d : n ≤ 2*k+2
    · have m : (prefixPairs n).card ≤ n := by
        unfold prefixPairs
        exact (card_le_card (filter_subset _ _)).trans (by simp)
      have c := positive_c₂
      have p : 0 < B := by linarith
      exact (Nat.cast_le.mpr (m.trans d)).trans (le_add_of_nonneg_right
        (by unfold forecast;positivity))
    let m := (n+1)/2
    obtain ⟨a,b⟩ := z m (by unfold m;omega)
    have t : ((prefixPairs n).card:ℝ) ≤ (prefixPairs m).card + ((Soft.twins m).card:ℝ) :=
      by exact_mod_cast prefix_le (n:=n) (m:=m) (by unfold m;omega)
    have v := b n (by unfold m;omega) (by unfold m;omega)
    linarith only [t,a,v,ih m (by unfold m;omega)]

theorem fixed_cost (C : ℝ) {d : ℝ} (hd : 0 < d) :
    ∀ᶠ n : ℕ in atTop, C < d * forecast n := by
  filter_upwards [hurdle_gt_power (s:=0) (by norm_num)
    (show 0 < (|C|+1)/d by positivity),Drift.scale_limit.eventually (eventually_gt_atTop 1),
    eventually_gt_atTop 1] with n h l x
  rw [Real.rpow_zero,mul_one,div_lt_iff₀ hd] at h
  have e : hurdle n ≤ forecast n :=
    div_le_self (Moving.positive x).le (by nlinarith)
  linarith only [h,mul_le_mul_of_nonneg_left e hd.le,le_abs_self C]

theorem global_failure (e : ¬ arbitrarily passes) {B : ℝ} (h : 0.326 < B) :
    ∀ᶠ n : ℕ in atTop, ((prefixPairs n).card:ℝ) < B * forecast n := by
  obtain ⟨y,a,b⟩ := exists_between h
  obtain ⟨C,w⟩ := prefix_barrier e a
  filter_upwards [fixed_cost C (sub_pos.mpr b)] with n t
  linarith only [w n,t]

theorem from_global {B : ℝ} (h : 0.326 < B)
    (g : ∀ N : ℕ, ∃ n ≥ N, B * forecast n ≤ ((prefixPairs n).card:ℝ)) :
    arbitrarily passes := by
  by_contra e
  obtain ⟨k,t⟩ := eventually_atTop.mp (global_failure e h)
  obtain ⟨n,u,b⟩ := g k
  exact (t n u).not_ge b

#print axioms from_global
#print axioms global_failure
end
end GapTwo.Moments
