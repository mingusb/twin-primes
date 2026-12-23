module
public import GapScore

@[expose] public section


/-! A smaller majorant can raise the stated price of 156-gaps and reduce
the credit from empty translates. Account for both changes exactly before
comparing two upper bounds on the same signed prime expression. -/
namespace PrimeWindows.Gap
open Finset Classical
noncomputable section

def ordinarySites (s : Finset ℕ) :=
  s.filter fun n => positions n ≠ ∅ ∧ ¬Consecutive n (n+156)

def netMass (s : Finset ℕ) (w t : ℕ → ℝ) :=
  (∑ n ∈ s, w n) + charge s (fun n => 2*t n-w n) - credit s w

theorem net_identity (s : Finset ℕ) (w t : ℕ → ℝ) :
    netMass s w t = 2*charge s t + ∑ n ∈ ordinarySites s, w n := by
  unfold netMass charge credit ordinarySites
  rw [sum_filter,← sum_add_distrib,← sum_sub_distrib,mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro n _
  by_cases c : Consecutive n (n+156)
  · have h : positions n ≠ ∅ := by
      intro e
      have b := endpoint_hits c
      norm_num [e] at b
    simp [toll,blank,c,h]
  by_cases h : positions n = ∅ <;> simp [toll,blank,c,h]

theorem net_mono {s : Finset ℕ} {w u : ℕ → ℝ} (t : ℕ → ℝ)
    (le : ∀ n ∈ s, w n ≤ u n) : netMass s w t ≤ netMass s u t := by
  rw [net_identity,net_identity]
  exact add_le_add le_rfl (sum_le_sum fun n h => le n (mem_filter.mp h).1)

def floorWeight (t : ℕ → ℝ) := fun n => max 0 (t n)

theorem least_net {s : Finset ℕ} {w t : ℕ → ℝ}
    (pos : ∀ n ∈ s, 0 ≤ w n) (minor : ∀ n ∈ s, t n ≤ w n) :
    netMass s (floorWeight t) t ≤ netMass s w t :=
  net_mono t fun n h => max_le (pos n h) (minor n h)

theorem keep_both (s : Finset ℕ) (w u t : ℕ → ℝ) :
    netMass s (fun n => min (w n) (u n)) t ≤ min (netMass s w t) (netMass s u t) :=
  le_min (net_mono t fun _ _ => min_le_left ..) (net_mono t fun _ _ => min_le_right ..)

theorem weight_saved (s : Finset ℕ) (w u t : ℕ → ℝ) :
    netMass s w t - netMass s (fun n => min (w n) (u n)) t =
      ∑ n ∈ ordinarySites s, max 0 (w n-u n) := by
  rw [net_identity,net_identity,add_sub_add_left_eq_sub,← sum_sub_distrib]
  apply sum_congr rfl
  intro n _
  rcases le_total (w n) (u n) with h|h
  · rw [min_eq_left h,sub_self,max_eq_left (sub_nonpos.mpr h)]
  rw [min_eq_right h,max_eq_right (sub_nonneg.mpr h)]

theorem floor_close {k : ℕ} {s : Finset ℕ} (t : ℕ → ℝ)
    (above : ∀ n ∈ s, k < n)
    (gain : netMass s (floorWeight t) t < score s t) : Close k := by
  exact signed_gain above (fun _ _ => le_max_left _ _) (fun _ _ => le_max_right _ _)
    (fun _ _ => le_rfl) (sub_lt_iff_lt_add.mp gain)

theorem choose_better {k : ℕ} {s : Finset ℕ} {w u t : ℕ → ℝ}
    (above : ∀ n ∈ s, k < n) (pw : ∀ n ∈ s, 0 ≤ w n) (pu : ∀ n ∈ s, 0 ≤ u n)
    (mw : ∀ n ∈ s, t n ≤ w n) (mu : ∀ n ∈ s, t n ≤ u n)
    (gain : netMass s (fun n => min (w n) (u n)) t < score s t) : Close k :=
  floor_close t above ((least_net (fun n h => le_min (pw n h) (pu n h))
    (fun n h => le_min (mw n h) (mu n h))).trans_lt gain)

#print axioms net_identity
#print axioms least_net
#print axioms keep_both
#print axioms weight_saved
#print axioms floor_close
#print axioms choose_better
end
end PrimeWindows.Gap
