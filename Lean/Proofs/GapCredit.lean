module
public import GapPrice

@[expose] public section


/-! Use the negative contribution of empty translates instead of
discarding it. The required evidence is a difference on identical
weights. No independent estimates are needed if the difference can
be bounded directly. -/
namespace PrimeWindows.Gap
open Finset Classical
noncomputable section

def blank (n : ℕ) : ℝ := if positions n = ∅ then 1 else 0
def credit (s : Finset ℕ) (w : ℕ → ℝ) := ∑ n ∈ s, w n * blank n

theorem refund {n k : ℕ} (large : k < n) (bad : ¬Close k) :
    ((positions n).card:ℝ) + blank n ≤ 1+toll n := by
  by_cases h : positions n = ∅
  · have : (0:ℝ) ≤ toll n := by unfold toll; split <;> norm_num
    simpa [blank,h] using this
  simpa [blank,h] using local_cost large bad

theorem improved {k : ℕ} {s : Finset ℕ} {w : ℕ → ℝ}
    (above : ∀ n ∈ s, k < n) (pos : ∀ n ∈ s, 0 ≤ w n)
    (gain : (∑ n ∈ s, w n) + charge s w < score s w + credit s w) : Close k := by
  by_contra bad
  apply gain.not_ge
  unfold score charge credit
  rw [← sum_add_distrib,← sum_add_distrib]
  apply sum_le_sum
  intro n hn
  rw [← mul_add]
  exact (mul_le_mul_of_nonneg_left (refund (above n hn) bad) (pos n hn)).trans_eq (by ring)

theorem nonnegative_credit {s : Finset ℕ} {w : ℕ → ℝ} (pos : ∀ n ∈ s, 0 ≤ w n) :
    0 ≤ credit s w := by
  apply sum_nonneg
  intro n hn
  apply mul_nonneg (pos n hn)
  unfold blank
  split <;> simp

theorem smaller_cost {s : Finset ℕ} {w : ℕ → ℝ} (pos : ∀ n ∈ s, 0 ≤ w n) :
    charge s w - credit s w ≤ charge s w := sub_le_self _ (nonnegative_credit pos)

theorem use_net {k : ℕ} {s : Finset ℕ} {w : ℕ → ℝ}
    (score1 : Supports k s w)
    (net : charge s w - credit s w ≤ 0.000006605 * ∑ n ∈ s, w n) : Close k := by
  obtain ⟨hs,hw,h⟩ := score1
  exact improved hs hw (by linarith only [net,h])

theorem net154 (budget : ∀ k : ℕ, ∃ s w, Supports k s w ∧
    charge s w - credit s w ≤ 0.000006605 * ∑ n ∈ s, w n) : RecursWithin 154 := by
  intro k
  obtain ⟨s,w,a,b⟩ := budget k
  exact use_net a b

/-- The same upper and lower bound infrastructure used for twins and the
Brun sum can improve either side. A certificate for the difference wins
whenever it is better than subtracting the separate allowances. -/
theorem merge_estimates {k : ℕ} {s : Finset ℕ} {w : ℕ → ℝ}
    (score1 : Supports k s w)
    (endpoints : PrimeWindows.Benchmark.Bounds (charge s w))
    (empty : PrimeWindows.Benchmark.Bounds (credit s w))
    (direct : PrimeWindows.Benchmark.Bounds (charge s w - credit s w))
    (enough : min direct.hi (endpoints.hi-empty.lo) ≤
        0.000006605 * ∑ n ∈ s, w n) : Close k :=
  use_net score1 ((le_min direct.upper (sub_le_sub endpoints.upper empty.lower)).trans enough)

#print axioms refund
#print axioms smaller_cost
#print axioms net154
#print axioms merge_estimates
end
end PrimeWindows.Gap
