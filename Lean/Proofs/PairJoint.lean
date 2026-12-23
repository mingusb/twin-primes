module
public import PairLedger

@[expose] public section


/-! Interface between the new twin ceiling, a price for excluding
semiprimes, and the test that still needs a bound on rejections. -/
namespace PrimeWindows.PairBand
open PrimeWindows.Benchmark
noncomputable section




theorem pool_bound {m K c : ℝ} (h : LargePool m) (b : StripPrice 3 4 K)
    (room : c < m-K*Real.log (4/3)) : SmallPool c := by
  have a := excluded_transfer h b (c:=c) (by simpa using room)
  exact a.mono fun _ s => s.le






end
end PrimeWindows.PairBand
