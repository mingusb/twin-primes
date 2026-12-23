module
public import BrunSources
public import RampStep

@[expose] public section


/-! The contribution already covered by the external analytic estimate. Each prime contributes its own smooth weight. The prime 5 belongs to two pairs. -/
namespace PrimeWindows.Brun
open Finset

open checks Real
noncomputable section

def paidAt (p : ℕ) := ramp (log p) / p
def paidPair (x : ℕ) := paidAt (x-1) + paidAt (x+1)
def paidTerm (x : ℕ) := if TwinsAt x then paidPair x else 0
def paidSum (a : ℕ) := ∑ x ∈ range a, paidTerm x

theorem paid_nonneg (n : ℕ) : 0 ≤ paidAt n :=
  div_nonneg (cutoff_nonneg _) (Nat.cast_nonneg _)

theorem prefix_nonneg (n : ℕ) : 0 ≤ paidSum n := by
  unfold paidSum
  apply sum_nonneg
  intro x _
  unfold paidTerm paidPair
  split
  · exact add_nonneg (paid_nonneg _) (paid_nonneg _)
  · exact le_rfl

theorem step_paid {a b : ℕ} (h : a ≤ b) :
    paidSum a + ∑ x ∈ centers a b, paidPair x = paidSum b := by
  rw [centers,sum_filter]
  exact sum_range_add_sum_Ico paidTerm h

theorem light {p q b : ℕ} (hp : 0 < p) (l : p ≤ q) (r : q ≤ b) :
    ramp (log p) / b ≤ paidAt q := by
  have p0 : 0 < (p:ℝ) := by positivity
  have q0 : 0 < (q:ℝ) := p0.trans_le (by exact_mod_cast l)
  unfold paidAt
  exact (div_le_div_of_nonneg_left (cutoff_nonneg _) q0 (Nat.cast_le.mpr r)).trans
    (div_le_div_of_nonneg_right (cutoff_mono (log_le_log p0 (Nat.cast_le.mpr l))) q0.le)

theorem pair_floor {a b x : ℕ} (ha : 402 ≤ a) (hx : x ∈ centers a b) :
    2*(ramp (log (↑(a-1:ℕ):ℝ)) / b) ≤ paidPair x := by
  have w := interval a b x hx
  rw [two_mul,paidPair]
  exact add_le_add (light (by omega) (by omega) (by omega))
    (light (by omega) (by omega) (by omega))

theorem pack {a b : ℕ} (big : 402 ≤ a) (ab : a ≤ b) :
    ((centers a b).card:ℝ) * (2*(ramp (log (↑(a-1:ℕ):ℝ))/ b))
    ≤ paidSum b - paidSum a := by
  rw [←step_paid ab,add_sub_cancel_left]
  simpa only [sum_const,nsmul_eq_mul] using
    (sum_le_sum fun x (hx : x ∈ centers a b) => pair_floor big hx)

#print axioms pack
end

end PrimeWindows.Brun
