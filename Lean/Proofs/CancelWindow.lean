module
public import GroupWindow
public import SingleConclusion

@[expose] public section


namespace Calculator.GroupPrice.Bonus
open Calculator.Cone MeasureTheory Set
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 4500

open PrimeWindows PrimeWindows.Benchmark PrimeWindows.TwinBins
open PrimeWindows.Benchmark.Overlap PrimeWindows.Benchmark.SieveDigits
open Calculator.TwinCharge Calculator.Switching Filter Real
attribute [local irreducible] trial SieveDigits.area TwinCharge.normal PairBand.saving DoubleSieve.credit total
open Calculator.Switching.Revised Calculator.SharedWindow
def strong : ℝ := 0.353433399618458
def light : ℝ := 0.353038660935258

theorem margin : LateWindow.room 9 newRate strong = -0.004235684386177 ∧
    LateWindow.room 10 newRate strong = 0.349197715232281 := by
  norm_num [LateWindow.room,newRate,strong]

theorem reduced_joint (u v r : ℝ) :
    r < LateWindow.room 9 (newRate-u) (strong+v) ↔
    0.004235684386177+r < u+9*v := by
  unfold LateWindow.room newRate strong
  constructor <;> intro h <;> linarith

theorem reduced_ticks (i : ℕ) :
    0 < LateWindow.room 9 (newRate-i*0.0005) strong ↔ 9 ≤ i := by
  unfold LateWindow.room newRate strong
  constructor
  · intro h
    by_contra! hn
    have e : (i:ℝ) ≤ 8 := by exact_mod_cast (show i ≤ 8 by omega)
    linarith
  · intro h
    have e : (9:ℝ) ≤ i := by exact_mod_cast h
    linarith

theorem reduced_finite_ticks (i : ℕ) :
    0 < headroom 9 (newRate-i*0.0005) strong ↔ 21 ≤ i := by
  unfold headroom newRate strong
  constructor
  · intro h
    by_contra! hn
    have e : (i:ℝ) ≤ 20 := by exact_mod_cast (show i ≤ 20 by omega)
    linarith
  · intro h
    have e : (21:ℝ) ≤ i := by exact_mod_cast h
    linarith

theorem linked (f : Alternative.first) (s : Alternative.extra) (w : bill)
    (k : LargePool 1.288597718360015)
    (a : StripPrice 3 4 K) (b : StripPrice 3372 5000 K) :
    CountLimit newRate ∧ SmallPool strong ∧ Supply 3372 5000 0.008048576575688 :=
  ⟨upper f s w,More.with_strips k a b⟩

theorem other : LateWindow.room 9 newRate light = -0.007788332534977 ∧
    LateWindow.room 10 newRate light = 0.345250328400281 := by
  norm_num [LateWindow.room,newRate,light]



end
end Calculator.GroupPrice.Bonus
