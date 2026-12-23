import GapSigned

/-! From a positive excess to a prime gap. This route uses the
weighted inequality before Song and Yue's two-prime theorem. -/
namespace PrimeWindows.Gap
open Finset Classical
noncomputable section

theorem mass_positive {k : ℕ} {s : Finset ℕ} {w : ℕ → ℝ} (h : Supports k s w) :
    (∑ n ∈ s, w n) < score s w := by
  have m := sum_nonneg h.2.1
  linarith only [m,h.2.2]

theorem from_score (supply : ∀ k, ∃ s w, Supports k s w) : TwoIn h34 := by
  intro k
  obtain ⟨s,w,h⟩ := supply k
  by_contra miss
  apply (mass_positive h).not_ge
  apply sum_le_sum
  intro n hn
  have late := h.1 n hn
  have no : ∀ i ∈ positions n, ∀ j ∈ positions n, ¬i < j := by
    intro i hi j hj lt
    obtain ⟨a,p⟩ := mem_filter.mp hi
    obtain ⟨b,q⟩ := mem_filter.mp hj
    exact miss ⟨n,late,i,a,j,b,lt,p,q⟩
  have small : (positions n).card ≤ 1 := card_le_one.mpr fun i hi j hj =>
    le_antisymm (le_of_not_gt (no j hj i hi)) (le_of_not_gt (no i hi j hj))
  have e : ((positions n).card:ℝ) ≤ 1 := by exact_mod_cast small
  exact mul_le_of_le_one_right (h.2.1 n hn) e

theorem published156 (supply : ∀ k, ∃ s w, Supports k s w) : RecursWithin 156 := by
  apply within (from_score supply)
  exact fun _ _ j hj => (Nat.sub_le ..).trans (data34.2.2.2.1 j hj)

/-- If 154 fails beyond k, every surviving translate either has no
hits, has one hit, or contains only the two consecutive endpoints.
This makes the comparison an equality on the original weights. -/
theorem exact_loss {k n : ℕ} (large : k < n) (bad : ¬Close k) :
    ((positions n).card:ℝ) + blank n = 1+toll n := by
  apply le_antisymm (refund large bad)
  have a : 0 ≤ blank n := by unfold blank; split <;> norm_num
  unfold toll
  split_ifs with c
  · linarith only [endpoint_hits c,a]
  by_cases h : positions n = ∅
  · simp [blank,h]
  have h' : 1 ≤ (positions n).card := card_pos.mpr (nonempty_iff_ne_empty.mpr h)
  have h'' : (1:ℝ) ≤ (positions n).card := by exact_mod_cast h'
  linarith only [h'',a]

theorem loss_identity {k : ℕ} {s : Finset ℕ} (w : ℕ → ℝ)
    (above : ∀ n ∈ s, k < n) (bad : ¬Close k) :
    score s w - (∑ n ∈ s, w n) = charge s w-credit s w := by
  have h : score s w + credit s w = (∑ n ∈ s, w n)+charge s w := by
    unfold score charge credit
    rw [← sum_add_distrib,← sum_add_distrib]
    apply sum_congr rfl
    intro n hn
    rw [← mul_add,exact_loss (above n hn) bad]
    ring
  linarith only [h]

#print axioms from_score
#print axioms published156
#print axioms loss_identity
end
end PrimeWindows.Gap
