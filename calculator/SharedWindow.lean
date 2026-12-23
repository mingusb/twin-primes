import ChenShared
/-! One set of signed mass and error hypotheses for both ends of a
window. Changing either side produces a new exact break-even inequality. -/
namespace Calculator.SharedWindow
open PrimeWindows PrimeWindows.Benchmark PrimeWindows.TwinBins
open PrimeWindows.Triple Calculator.SharpRows Calculator.LiveValues
open Calculator.ChenCharge Calculator.TwinCharge SieveDigits Overlap
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
def upperRate : ℝ := 3.185798639492895
def keptRate : ℝ := 0.353237058272697

structure WindowInputs : Prop where
  original : Alternative.first
  moved : Alternative.extra
  pairs : PairBand.PairSieve
  pay : switchedPrice li
  rows : Rows
  ordinary : Ordinary
  products : After ChenCharge.extra (scaled li)
  triples : Cost K denseJ
  strip : StripPrice 3 4 K

theorem rates (v : WindowInputs) : CountLimit upperRate ∧ SmallPool keptRate := by
  refine ⟨revised_goal v.original v.moved v.pay v.pairs, ?_⟩
  exact certified_floor (li_pool v.rows v.ordinary v.products v.triples)
    v.strip (by unfold keptRate; norm_num [debitHi])

theorem room : LateWindow.room 9 upperRate keptRate = -0.006665115038622 ∧
    LateWindow.room 10 upperRate keptRate = 0.346571943234075 := by
  norm_num [LateWindow.room,upperRate,keptRate]

theorem joint (u v r : ℝ) :
    r < LateWindow.room 9 (upperRate-u) (keptRate+v) ↔
    0.006665115038622+r < u+9*v := by
  unfold LateWindow.room upperRate keptRate
  constructor <;> intro h <;> linarith

theorem ticks (i : ℕ) :
    0 < LateWindow.room 9 (upperRate-i*0.0005) keptRate ↔ 14 ≤ i := by
  unfold LateWindow.room upperRate keptRate
  constructor
  · intro h
    by_contra! hn
    have e : (i:ℝ) ≤ 13 := by exact_mod_cast (show i ≤ 13 by omega)
    linarith
  · intro h
    have e : (14:ℝ) ≤ i := by exact_mod_cast h
    linarith

theorem finite_ticks (i : ℕ) :
    0 < headroom 9 (upperRate-i*0.0005) keptRate ↔ 26 ≤ i := by
  unfold headroom upperRate keptRate
  constructor
  · intro h
    by_contra! hn
    have e : (i:ℝ) ≤ 25 := by exact_mod_cast (show i ≤ 25 by omega)
    linarith
  · intro h
    have e : (26:ℝ) ≤ i := by exact_mod_cast h
    linarith

theorem ten (v : WindowInputs) {r g : ℝ} (hr : 0 ≤ r) (hg : 0 ≤ g)
    (slack : r + g < 0.346571943234075) (few : Rejections 10 r) :
    ∀ B : ℕ, ∃ y > B, g*forecast y < primeCount (10*y) - primeCount y := by
  exact LateWindow.abundance (by decide) (rates v).1 (rates v).2
    (by norm_num [upperRate]) hr hg (by rw [show (↑(10:ℕ):ℝ) = 10 by norm_num,room.2]; exact slack) few

#print axioms rates
#print axioms joint
#print axioms ticks
#print axioms finite_ticks
#print axioms ten
end
end Calculator.SharedWindow
