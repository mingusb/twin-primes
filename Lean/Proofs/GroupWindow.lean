module
public import GroupBudget

@[expose] public section


namespace Calculator.GroupPrice
open Calculator.Cone MeasureTheory Set
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 4500

open PrimeWindows PrimeWindows.Benchmark PrimeWindows.TwinBins
open PrimeWindows.Benchmark.Overlap PrimeWindows.Benchmark.SieveDigits
open Calculator.TwinCharge Calculator.Switching Filter Real
attribute [local irreducible] trial SieveDigits.area TwinCharge.normal PairBand.saving DoubleSieve.credit total
open Calculator.Switching.Revised Calculator.SharedWindow
theorem margin : LateWindow.room 9 newRate Revised.rate = -0.005996006498026 ∧
    LateWindow.room 10 newRate Revised.rate = 0.347241801774671 := by
  norm_num [LateWindow.room,newRate,Revised.rate]

theorem reduced_joint (u v r : ℝ) :
    r < LateWindow.room 9 (newRate-u) (Revised.rate+v) ↔
    0.005996006498026+r < u+9*v := by
  unfold LateWindow.room newRate Revised.rate
  constructor <;> intro h <;> linarith

theorem reduced_ticks (i : ℕ) :
    0 < LateWindow.room 9 (newRate-i*0.0005) Revised.rate ↔ 12 ≤ i := by
  unfold LateWindow.room newRate Revised.rate
  constructor
  · intro h
    by_contra! hn
    have e : (i:ℝ) ≤ 11 := by exact_mod_cast (show i ≤ 11 by omega)
    linarith
  · intro h
    have e : (12:ℝ) ≤ i := by exact_mod_cast h
    linarith

theorem reduced_finite_ticks (i : ℕ) :
    0 < headroom 9 (newRate-i*0.0005) Revised.rate ↔ 25 ≤ i := by
  unfold headroom newRate Revised.rate
  constructor
  · intro h
    by_contra! hn
    have e : (i:ℝ) ≤ 24 := by exact_mod_cast (show i ≤ 24 by omega)
    linarith
  · intro h
    have e : (25:ℝ) ≤ i := by exact_mod_cast h
    linarith

theorem linked (f : Alternative.first) (s : Alternative.extra) (w : bill)
    (k : LargePool 1.288402127014254)
    (a : StripPrice 3 4 K) (b : StripPrice 3372 5000 K) :
    CountLimit newRate ∧ SmallPool Revised.rate ∧ Supply 3372 5000 0.00785298522992 :=
  ⟨upper f s w,stronger_strips k a b⟩



end
end Calculator.GroupPrice
