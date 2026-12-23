import LateThreshold
import ScoreProof
import ShiftTransferRows

/-! Formulas shared by the calculator and the late-window comparison.
The two denominator bounds and the numerator bound include the tolerance. -/
namespace Calculator.LiveValues
open PrimeWindows PrimeWindows.Benchmark PrimeWindows.Gap PrimeWindows.Triple
open SieveDigits Recompute
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 10000

def liveP : ℝ := 0.95537383807583
def liveOld : ℝ := 0.95534898496820
def liveNew : ℝ := 0.95534895006331
def liveScore (p d : ℝ) := 10^6 * (p/d - 1)
def liveMass (p d c : ℝ) := 10^6 * ((p-d)/c - 6*Flanks.tol)
def liveC : ℝ := 0.01670483142510
def liveJ : ℝ := 0.0099051411393
def livePool (k six layer : ℝ) := (9.0727893226+six-k*1.213997009798503+layer)/4
def liveStrip : ℝ := 0.393931872294492
def livePair : ℝ := 0.00159551748790439539514
def gainLate (m : ℝ) := m
def supplyLate (m a r : ℝ) := (a+r)/m
def scaleLate (a c r : ℝ) := (a+r)/c
def capLate (m c r : ℝ) := m*c-r

theorem inputs :
    liveP ≤ adjusted integralLoss ∧
    (0 < value0 integralLoss ∧ value0 integralLoss ≤ liveOld) ∧
    (0 < value1 integralLoss ∧ value1 integralLoss ≤ liveNew) := enclosure integralLoss

theorem scores :
    26.01468 < liveScore liveP liveOld ∧
    26.05122 < liveScore liveP liveNew ∧
    24.559730 < liveMass liveP liveNew 1.013366659 ∧
    originalLoss 26.01468 < 0.9999680863 ∧
    24.55710764 < 10^6 * relaxed 0.000024559730 Flanks.tol := by
  norm_num [liveScore,liveP,liveOld,liveNew,liveMass,Flanks.tol,originalLoss,relaxed]

theorem deposits : liveC ≤ SharpRows.C ∧ liveJ ≤ SharpRows.J ∧ livePair ≤ PairBand.saving :=
  ⟨SharpRows.credits.1,SharpRows.credits.2,PairPrice.integral⟩

theorem debit : 4*livePool K liveC liveJ <
    Marked.rest+SharpRows.C-SharpRows.onePrice-(K*total-SharpRows.J) := by
  norm_num [Marked.rest,subtotal,K,livePool,liveC,liveJ]
  linarith only [PatternMass.exact_total,SharpRows.head,SharpRows.credits.1,SharpRows.credits.2]

theorem values :
    1.288268806639960 ≤ livePool K liveC liveJ ∧
    livePool K liveC liveJ < 1.288268806639961 ∧
    0.35310448789840 ≤ 1.288268806639960 - debitHi ∧
    1.288268806639960 - debitHi < 0.35310448789841 ∧
    0.00771966485563 ≤ keep 1.288268806639960 K liveStrip ∧
    keep 1.288268806639960 K liveStrip < 0.00771966485564 := by
  norm_num [K,livePool,liveC,liveJ,debitHi,keep,liveStrip]

theorem supply_iff {m a c r : ℝ} (p : 0 < m) :
    r < LateWindow.room m a c ↔ supplyLate m a r < c := by
  rw [supplyLate,div_lt_iff₀ p,LateWindow.room]
  constructor <;> intro h <;> linarith only [h]

theorem scale_iff {m a c r : ℝ} (p : 0 < c) :
    r < LateWindow.room m a c ↔ scaleLate a c r < m := by
  rw [scaleLate,div_lt_iff₀ p,LateWindow.room]
  constructor <;> intro h <;> linarith only [h]

theorem cap_iff {m a c r : ℝ} :
    r < LateWindow.room m a c ↔ a < capLate m c r := by
  rw [capLate,LateWindow.room]
  constructor <;> intro h <;> linarith only [h]

#print axioms inputs
#print axioms debit
#print axioms values
#print axioms scores
end
end Calculator.LiveValues
