module
public import WheelSpacing

@[expose] public section


namespace PrimeWindows.Brun.Pole.Gu
open Real Set MeasureTheory Finset Filter Topology
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 4600

namespace Wheel

def spent (t : ℝ) (n : ℕ) := ∑ i ∈ rough n, ticket ∅ (t^2) i
def ledger (t : ℝ) (n : ℕ) := spent t n + t/4 * price (spot n t)

theorem transfer_amount {t : ℝ} (ht : 0 < t) (n : ℕ) :
    ticket ∅ (t^2) n = t^2 * fee (n*t) := by
  rw [ticket,fee,mul_pow]
  by_cases k : n = 0
  · simp [k]
  have hn : 0 < (n:ℝ) := by positivity
  field_simp

theorem bill_step {n : ℕ} (h : 4 ≤ n) {t : ℝ} (ht : 0 < t) :
    ledger t (n+1) ≤ ledger t n := by
  by_cases a : n.Coprime 210
  · have out : n ∉ rough n := fun b => (lt_irrefl n) (mem_range.mp (mem_filter.mp b).1)
    obtain ⟨s,u,v⟩ := place h a ht
    have j : spot n t ≤ spot (n+1) t := by linarith
    have k := coupon _ _ _ s j v (mul_pos (Nat.cast_pos.mpr (by omega)) ht)
    have d := mul_le_mul_of_nonneg_left k ht.le
    rw [u] at d
    unfold ledger spent
    rw [(event a).1,Finset.sum_insert out,transfer_amount ht,u]
    linarith only [d]
  unfold ledger spent spot
  rw [(skip a).1,(skip a).2]

theorem later {m n : ℕ} (hm : 4 ≤ m) (h : m ≤ n) {t : ℝ} (ht : 0 < t) :
    spent t n ≤ ledger t m := by
  have f : ledger t n ≤ ledger t m := by
    induction n, h using Nat.le_induction with
    | base => exact le_rfl
    | succ k hk ih => exact (bill_step (hm.trans hk) ht).trans ih
  exact (le_add_of_nonneg_right (mul_nonneg (by positivity : 0 ≤ t/4)
    (plus (spot n t)))).trans f

theorem starts (t : ℝ) : ledger t 4 = |res ∅ (t^2)| + t/4*price (3*t) := by
  have h : rough 4 = {1} := by decide
  have j : idx 4 = 1 := by decide
  unfold ledger spent spot
  rw [h,j,sum_singleton,ticket]
  norm_num

theorem begin14 (t : ℝ) :
    ledger t 14 = |res ∅ (t^2)| + ticket ∅ (t^2) 11 + ticket ∅ (t^2) 13 +
      t/4*price (11*t) := by
  have h : rough 14 = {1,11,13} := by decide
  have j : idx 14 = 3 := by decide
  unfold ledger spent spot
  rw [h,j,sum_insert (by decide),sum_insert (by decide),sum_singleton]
  rw [ticket]
  norm_num
  ring

end Wheel

end
end PrimeWindows.Brun.Pole.Gu
