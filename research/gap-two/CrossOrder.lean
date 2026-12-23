import CrossTwo

namespace GapTwo.Cross
open Strip Strip.Survivor Finset Filter Real Classical
open GapTwo.Chen hiding charge depth
open GapTwo.Lift hiding charge depth target
open GapTwo.Moments
open GapTwo.Profile
open ArithmeticFunction hiding log
open scoped Topology
open GapTwo.Paired
noncomputable section

theorem charge_pos {r : ℝ} {m j : ℕ} (p : 0 < r) (h : m < j) :
    0 < charge m r j := by
  have a := (lead_pos m).trans_le (residual_increases (by omega) (show m+1 ≤ j from h))
  have b := zero_lt_one.trans_le (gain_ge m)
  rw [charge]
  positivity

theorem one_degree (d X : ℕ) (tag : ℕ → ℕ) {j : ℕ} {r : ℝ} (p : 0 < r) (q : 0 < j) :
    (bin X tag j:ℝ)*charge (2*d+1) r j ≤ omitted X tag (2*d+1) r := by
  have v (k : ℕ) : 0 ≤ deductionAt (2*d+1) r k := by
    rw [deductionAt];split
    · exact le_rfl
    next h => exact (charge_bounds p.le _ (Nat.pos_of_ne_zero h)).1
  have z := Paired.restrict (W:={j}) X tag v
  rw [sum_singleton,deductionAt,if_neg q.ne',mul_comm] at z
  rw [all_columns]
  exact z

def ratio (m j : ℕ) (a b : ℝ) := charge j a (j+1) / charge m b j

theorem ratio_pos {m j : ℕ} {a b : ℝ} (h : m < j) (p : 0 < a) (q : 0 < b) :
    0 < ratio m j a b :=
  div_pos (charge_pos p (Nat.lt_succ_self _)) (charge_pos q h)

theorem factor (m j : ℕ) (t L : ℝ) :
    charge m (t/L) j = charge m t j / L^j := by
  rw [charge,charge,div_pow]
  ring

theorem relative {m j : ℕ} {b : ℝ} (a L : ℝ) (q : 0 < b) (h : m < j) :
    charge j (a/L) (j+1) = (ratio m j a b/L)*charge m (b/L) j := by
  have w := charge_pos q h
  rw [factor,factor,pow_succ,ratio]
  by_cases s : L=0
  · simp [s]
  field_simp

theorem between {d e X : ℕ} {a b : ℝ} (tag : ℕ → ℕ) (h : d<e)
    (l : 0 < Drift.scale X) (p : 0 < a) (q : 0 < b) :
    (a/Drift.scale X)*dropAt (sample X tag) (2*e+1) (a/Drift.scale X) ≤
    ratio (2*d+1) (2*e+1) a b / Drift.scale X * omitted X tag (2*d+1) (b/Drift.scale X) +
    2 * (a/Drift.scale X) * omitted X tag (2*e+1) (a/Drift.scale X) := by
  have v : 2*d+1 < 2*e+1 := by omega
  refine (drop_bill e X tag (by positivity)).trans (add_le_add_left ?_ _)
  rw [relative a _ q v, mul_left_comm]
  exact mul_le_mul_of_nonneg_left (one_degree d X tag (by positivity) (by omega))
    (div_pos (ratio_pos v p q) l).le

#print axioms charge_pos
#print axioms one_degree
#print axioms ratio_pos
#print axioms factor
#print axioms relative
#print axioms between
end
end GapTwo.Cross
