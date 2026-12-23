import Export

/-! Opportunities exposed by the full-table comparison. All analytic
inputs remain parameters. The search cannot manufacture the assumptions. -/
namespace Calculator.AutoBounds
open PrimeWindows PrimeWindows.Benchmark PrimeWindows.Benchmark.Overlap
open PrimeWindows.Triple SieveDigits
set_option maxHeartbeats 2800000
set_option maxRecDepth 6500

theorem supply {res : ℕ → ℝ} (a : Before res) (b : After res sixSaving)
    (h : Marked.NewRows) (q : Cost K tripleSaving) (mass : MassInput) :
    LargePool 1.288165679825901075486943058414 := by
  apply combine_rows a b h q mass (by norm_num [K])
  rw [digits.1,digits.2]
  norm_num [Marked.rest,subtotal,K]
  linarith only [Marked.discount]

theorem retained (l : LargePool 1.288165679825901075486943058414)
    (fee : StripPrice 3 4 K) :
    SmallPool 0.353001361084344629366325734511 := by
  apply certified_floor l fee
  norm_num [debitHi]

theorem smaller_window (a : ℝ) :
    0 < headroom 9 a 0.353001361058 ↔
      a < 26026002268006099/8208007812500000 := by
  unfold headroom
  constructor <;> intro h <;> linarith only [h]

theorem first_tick (i : ℕ) :
    0 < headroom 9 (3.1858547324-i*0.0005) 0.353001361058 ↔ 31 ≤ i := by
  rw [smaller_window]
  constructor
  · intro h
    by_contra! hn
    have t : (i:ℝ) ≤ 30 := by exact_mod_cast (show i ≤ 30 by omega)
    linarith only [h,t]
  · intro h
    have t : (31:ℝ) ≤ i := by exact_mod_cast h
    linarith only [t]

theorem no_eight {a c m : ℝ} (ha : 3.1558547324 ≤ a)
    (hc : c ≤ 0.353001361084344629366325734511)
    (lo : 0 ≤ m) (hi : m ≤ 8) : headroom m a c < 0 := by
  unfold headroom
  linarith only [ha,hi,mul_le_mul_of_nonneg_left hc lo]

#print axioms supply
#print axioms retained
#print axioms first_tick
#print axioms no_eight
end Calculator.AutoBounds
