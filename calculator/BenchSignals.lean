import SwitchJoint
import AggregateRows
import PairBudget

namespace Calculator.BenchSignals
open PrimeWindows PrimeWindows.Gap PrimeWindows.Gap.Extract PrimeWindows.Gap.Extract.Modular
open PrimeWindows.Benchmark SieveDigits Calculator.LiveValues
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 6000

def sizes34 (L : ℕ) :=
  let N := (L+2)/14
  let offset := 24 - 24*min 1 (N/31201)
  max (max ((244*N-79)/3120) ((47*N-offset)/600)) (5596 * min 1 (N/71428))
def sizes50 (L : ℕ) :=
  max (max ((2403*((L+2)/6)-1)/115345) ((500*L-376000)/142529))
    (3509 * min 1 (L/1000000))
theorem seven {E : ℕ → Prop} (a : Captures E) (L : ℕ) : sizes34 L ≤ Tally E 0 L := by
  obtain ⟨h,u,g⟩ := Last.alternatives a (N:=(L+2)/14) (L:=L) (by omega)
  dsimp only [sizes34]
  rw [max_le_iff]
  constructor
  · rw [max_le_iff]
    by_cases small : 31200 < (L+2)/14
    · specialize g small
      omega
    omega
  by_cases k : 71428 ≤ (L+2)/14
  · have m := (Last.by_two_slots a (L:=L) (N:=71428) (by omega)).2 rfl
    omega
  omega

theorem three {E : ℕ → Prop} (a : Counts.MeetsAll 50 E) (L : ℕ) : sizes50 L ≤ Tally E 0 L := by
  have h := Triad.all_cutoffs a (n:=(L+2)/6) (L:=L) (by omega)
  have g := Triad.all_paired a L
  unfold Triad.floor50 at g
  unfold sizes50
  rw [max_le_iff,max_le_iff]
  refine ⟨⟨by omega,g⟩,?_⟩
  by_cases k : 1000000 ≤ L
  · have m := Triad.net_million a k
    omega
  omega

def directDiscount : ℝ := 242767641135786986578131721 / 10^30
def drift (a b : ℝ) := 10*a+b
def chargeDrift (a b : ℝ) := 1.473*a+0.886*b
def lowerDrift (start cost : ℝ) :=
  start+0.007101027607966723398140312167-cost/10^18
def upperDrift (start tail d e : ℝ) :=
  start+0.006858296086946209851500326200+2*d/99999999999999999+
    2*e/999999999999999999+tail
def earnedSix (credit : ℝ) := 3.26565567*credit/(16/5)
def switchedLi : ℝ := 5.81637/1.781072415
def fullLi (correction : ℝ) := 3.186386651492895-2*correction/5

def fullPool (k six layer : ℝ) := (9.0727923226+six-k*1.213997009798503+layer)/4

theorem released_rounding (k six layer : ℝ) :
    fullPool k six layer = livePool k six layer + 0.00000075 := by
  unfold fullPool livePool
  ring

theorem reference :
    sizes34 1000000 = 5596 ∧ sizes50 1000000 = 3509 ∧
    fullLi liveCorrection = SharedWindow.upperRate ∧
    Calculator.upper K (livePair+liveCorrection) ≤ Switching.base20 ∧
    fullPool K (earnedSix liveC) ChenCharge.denseJ ≥ 1.288402127014254 ∧
    (1.288402127014254:ℝ)-debitHi ≥ Switching.Revised.rate := by
  norm_num [sizes34,sizes50,fullLi,liveCorrection,SharedWindow.upperRate,Calculator.upper,
    K,livePair,Switching.base20,fullPool,earnedSix,liveC,ChenCharge.denseJ,debitHi,
    Switching.Revised.rate]

#print axioms seven
#print axioms three
#print axioms reference
end
end Calculator.BenchSignals
