import CancelResult
import SingleFloor

namespace Calculator.Switching.More
open PrimeWindows PrimeWindows.Triple PrimeWindows.Benchmark Finset Real Filter Classical
open TwinCharge ChenCharge SharpRows SieveDigits Overlap LiveValues PrimeWindows.Regions
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 5000

/-- The coefficient is charged only on triples for which the product
minus two is prime. No enlarged support of almost primes is needed. -/
abbrev directSum := SinglePrice.saving

theorem by_rows (a : Price r12 K (SinglePrice.deduction 420 1680 1680))
    (b : Price r13 K (SinglePrice.deduction 700 1440 1440))
    (c : Price r14 K (SinglePrice.deduction 1440 1680 0)) :
    Cost K directSum := Triple.combine a b c

theorem lighter (s : ChenCharge.Rows) (h : Ordinary) (r : After ChenCharge.extra credit)
    (q : Cost K directSum) : LargePool 1.288202979676815 := by
  apply enough s h r q
  have a : 4*1.288202979676815 ≤
      9.0727923226+0.01782993646422-K*1.213997009798503+0.0085137282476 := by
    norm_num [K]
  exact a.trans (add_le_add le_rfl SinglePrice.dense_cells)

theorem all_three (s : ChenCharge.Rows) (h : Ordinary) (r : After ChenCharge.extra credit)
    (q : Cost K directSum)
    (p : StripPrice 3 4 K) (t : StripPrice 3372 5000 K) :
    LargePool 1.288202979676815 ∧ SmallPool 0.353038660935258 ∧
      Supply 3372 5000 0.007653837892488 := by
  have l := lighter s h r q
  exact ⟨l,two_strips l p t (by norm_num [debitHi]) (by norm_num [K])⟩

#print axioms by_rows
#print axioms lighter
#print axioms all_three
