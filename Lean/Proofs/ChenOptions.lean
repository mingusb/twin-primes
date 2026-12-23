module
public import ChenCommon
public import LiveAlternate

@[expose] public section


namespace Calculator.ChenCharge
open PrimeWindows PrimeWindows.Triple PrimeWindows.Benchmark Finset Real Classical
noncomputable section
set_option maxHeartbeats 1000000
set_option maxRecDepth 3000

open Filter PrimeWindows.Benchmark.Overlap SieveDigits SharpRows LiveValues
def denseJ : ℝ := 0.0100926829804

/-- The triple and the remaining switched charge may share a price.
None of these hypotheses contains a lower bound on the positive count. -/
structure Inputs (g : ℝ) : Prop where
  rows : Rows
  single : Ordinary
  nonnegative : 0 ≤ g
  remaining : After extra (scaled g)
  triple : Cost K denseJ

theorem values :
    3.242373213322401 < crossing K denseJ ∧ crossing K denseJ < 3.242373213322402 ∧
    1.288370991895976 < guarantee K denseJ liveC ∧
    guarantee K denseJ liveC < 1.288370991895977 ∧
    1.288381841681234 < priced K denseJ liveC ∧ priced K denseJ liveC < 1.288381841681235 := by
  norm_num [guarantee,priced,crossing,K,liveC,denseJ]

theorem envelope {g : ℝ} (v : Inputs g)
    (q : g ≤ crossing K denseJ → Cost g 0) : LargePool 1.288370991895976 := by
  have z := uniform v.rows v.single v.nonnegative (by norm_num [K] : 0 ≤ K)
    (by norm_num [liveC]) le_rfl v.remaining q (fun _ => v.triple)
  filter_upwards [z] with x h
  exact (mul_le_mul_of_nonneg_right values.2.2.1.le (forecast_ge x)).trans h


theorem strip_log : region liveC/4 ≤ log (4/3) ∧ region liveC/4 ≤ log (5000/3372) := by
  have c : region liveC/4 ≤ log (4/3) := by
    have h := certified_debit.1
    unfold K debitLo at h
    norm_num [region,liveC]
    linarith only [h]
  exact ⟨c,c.trans (log_le_log (by norm_num) (by norm_num))⟩

theorem stronger {g : ℝ} (v : Inputs g) (f : StripPrice 3 4 (min g K))
    (q : StripPrice 3372 5000 (min g K)) :
    SmallPool 0.35321752293967 ∧ Supply 3372 5000 0.00783269989690 := by
  constructor
  · have r := strip_pool (c:=liveC) (z:=0.35321752293967)
      v.rows v.single v.nonnegative (by norm_num [K]) (by norm_num [liveC])
      le_rfl v.remaining v.triple f (by simpa using strip_log.1) (by
        push_cast
        have h := certified_debit.2
        unfold debitHi at h
        linarith only [values.2.2.2.2.1,h])
    exact r.mono fun _ h => h.le
  · apply strip_pool (c:=liveC) v.rows v.single v.nonnegative
      (by norm_num [K]) (by norm_num [liveC]) le_rfl v.remaining v.triple q
    · simpa using strip_log.2
    · push_cast
      linarith only [values.2.2.2.2.1,strip_room]




#print axioms envelope
#print axioms stronger

end
end Calculator.ChenCharge
