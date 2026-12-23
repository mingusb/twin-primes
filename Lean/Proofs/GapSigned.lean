module
public import GapCredit

@[expose] public section


/-! Price consecutive endpoints using a signed minorant of the full weight.
This is a pointwise argument. The form of the minorant is suggested by
Song and Yue, 2612.03065, §3.1098. No estimate of a prime correlation
is built into the comparison. -/
namespace PrimeWindows.Gap
open Finset Classical
noncomputable section

theorem endpoint_hits {n : ℕ} (h : Consecutive n (n+156)) :
    2 ≤ ((positions n).card : ℝ) := by
  have a : 0 ∈ positions n := mem_filter.mpr ⟨data34.2.1,by simpa using h.1⟩
  have b : 156 ∈ positions n := mem_filter.mpr ⟨data34.2.2.1,h.2.1⟩
  have sub : ({0,156} : Finset ℕ) ⊆ positions n := by
    intro i hi
    simp only [mem_insert,mem_singleton] at hi
    rcases hi with rfl | rfl
    · exact a
    · exact b
  have ht := card_le_card sub
  rw [show ({0,156} : Finset ℕ).card = 2 by decide] at ht
  exact_mod_cast ht

theorem signed_local {k n : ℕ} {w t b : ℝ} (above : k < n) (bad : ¬Close k)
    (pos : 0 ≤ w) (minor : t ≤ w) (price : 2*t-w ≤ b) :
    t * (positions n).card + w * blank n ≤ w + b * toll n := by
  have a := mul_le_mul_of_nonneg_left (refund above bad) pos
  have r : (0:ℝ) ≤ (positions n).card := by positivity
  unfold toll at *
  split_ifs at * with h
  · have ht := mul_nonneg (sub_nonneg.mpr minor) (sub_nonneg.mpr (endpoint_hits h))
    linarith only [price,a,ht]
  · have ht := mul_le_mul_of_nonneg_right minor r
    linarith only [a,ht]

theorem signed_gain {k : ℕ} {s : Finset ℕ} {w t b : ℕ → ℝ}
    (above : ∀ n ∈ s, k < n) (pos : ∀ n ∈ s, 0 ≤ w n)
    (minor : ∀ n ∈ s, t n ≤ w n) (price : ∀ n ∈ s, 2*t n-w n ≤ b n)
    (gain : (∑ n ∈ s, w n) + charge s b < score s t + credit s w) : Close k := by
  by_contra bad
  apply gain.not_ge
  unfold score charge credit
  rw [← sum_add_distrib,← sum_add_distrib]
  exact sum_le_sum fun n hn => signed_local (above n hn) bad (pos n hn)
    (minor n hn) (price n hn)

theorem scalar_gain {k : ℕ} {s : Finset ℕ} {w y z : ℕ → ℝ}
    (above : ∀ n ∈ s, k < n) (pos : ∀ n ∈ s, 0 ≤ w n)
    (minor : ∀ n ∈ s, y n ^ 2 - z n ^ 2 ≤ w n)
    (gain : (∑ n ∈ s, w n) + charge s (fun n => y n ^ 2) <
      score s (fun n => y n ^ 2 - z n ^ 2) + credit s w) : Close k := by
  refine signed_gain above pos minor ?_ gain
  intro n hn
  linarith only [minor n hn,sq_nonneg (z n)]

/-- Recover the old criterion by setting T = B = W. One may also
use the exact signed price B = 2T - W or any convenient upper bound. -/
theorem mixed154 {ε : ℝ}
    (budget : ∀ k : ℕ, ∃ (s : Finset ℕ) (w t b : ℕ → ℝ),
      (∀ n ∈ s, k < n) ∧ (∀ n ∈ s, 0 ≤ w n) ∧
      (∀ n ∈ s, t n ≤ w n) ∧ (∀ n ∈ s, 2*t n-w n ≤ b n) ∧
      (1+ε)*(∑ n ∈ s, w n) < score s t ∧
      charge s b - credit s w ≤ ε*(∑ n ∈ s, w n)) : RecursWithin 154 := by
  intro k
  obtain ⟨s,w,t,b,hs,hw,ht,hb,p,q⟩ := budget k
  exact signed_gain hs hw ht hb (by linarith only [p,q])

#print axioms endpoint_hits
#print axioms signed_gain
#print axioms scalar_gain
#print axioms mixed154
end
end PrimeWindows.Gap
