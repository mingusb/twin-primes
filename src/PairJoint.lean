import PairLedger

/-! Interface between the new twin ceiling, a price for excluding
semiprimes, and the test that still needs a bound on rejections. -/
namespace PrimeWindows.PairBand
open PrimeWindows.Benchmark
noncomputable section

/-- Ibarra, Theorem B, in the normalization used by Runbo Li. -/
def ChenIbarra := LargePool 1.2806

/-- Wei's last four-slot cost, rounded up. -/
def WeiStrip := StripPrice 3 4 3.250687

theorem wei_rounding :
    (3929839217556685433665497:ℝ)/2^80 < 3.250687 := by norm_num

theorem pool_bound {m K c : ℝ} (h : LargePool m) (b : StripPrice 3 4 K)
    (room : c < m-K*Real.log (4/3)) : SmallPool c := by
  have a := excluded_transfer h b (c:=c) (by simpa using room)
  exact a.mono fun _ s => s.le

theorem withWei (l : ChenIbarra) (b : WeiStrip) : SmallPool 0.345435 :=
  pool_bound l b (by linarith only [ratio34])

theorem withZhu (l : LargePool 1.28203981) (b : StripPrice 3 4 3.236490787) :
    SmallPool 0.350959 :=
  pool_bound l b (by linarith only [ratio34])

theorem ceiling_to_test (p : OtherTerms 0.195422655864) (q : PairSieve)
    {a ε : ℝ} (l : SmallPool a) (pos : 0 < ε)
    (need : RejectBudget 3.186442 a ε) : PaperLib.Nat.TwinPrimeConjecture :=
  solve (fixed p q) l pos need

theorem improved_ceiling_to_test (p : OtherTerms 0.195338893222) (q : PairSieve)
    {a ε : ℝ} (l : SmallPool a) (pos : 0 < ε)
    (need : RejectBudget 3.186387 a ε) : PaperLib.Nat.TwinPrimeConjecture :=
  solve (refined p q) l pos need

theorem more_room (x : ℕ) (ε l r : ℝ) :
    credit 3.203 1.2759 0.20052 ε x l r ≤ credit 3.186387 1.2806 0.345435 ε x l r :=
  credit_improves (forecast_ge _) (forecast_ge _) (by norm_num) (by norm_num)
    (by norm_num) le_rfl le_rfl

#print axioms withWei
#print axioms withZhu
#print axioms improved_ceiling_to_test
#print axioms more_room
end
end PrimeWindows.PairBand
