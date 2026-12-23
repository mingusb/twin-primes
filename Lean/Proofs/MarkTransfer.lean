module
public import MarkVariables

@[expose] public section


/-! Feed the prices into the two-count sieve. Separate the terms
counting one prescribed prime from every other signed row. We state
exactly which analytic inequalities the transfer consumes. -/
namespace PrimeWindows.Benchmark.Marked
open SieveDigits PrimeWindows.Triple Real MeasureTheory Filter
open scoped Topology
noncomputable section
open Finset Classical

/-- Li rows 9 and 10 with the vanishing endpoint strips removed.
The original cutoff is X^(1/12). Each prescribed divisor is counted. -/
def singles (x : ℕ) : ℝ :=
  ∑ p ∈ (Icc 1 x).filter Nat.Prime,
    if ∀ q ∈ (p+2).primeFactors, x ≤ q^12 then
      (((p+2).primeFactors.filter fun d => x^2 ≤ d^7 ∧ d^3 < x).card : ℝ)
    else 0

/-- Remove Li (51),(52) and the old row-10 credit from Ibarra §7.
The unsigned single-prime count is moved to the right side. -/
def rest := subtotal + 0.111039 + 1.169696 - 0.002741819







set_option exponentiation.threshold 8192 in
theorem first_multiple {y : ℕ} (big : 2^4096 ≤ y) :
    (∀ m, 1 ≤ m → m < 10 → balanceAt 3.1870248585 0.347475438 y m ≤ 0) ∧
    0.28094*forecast y < balanceAt 3.1870248585 0.347475438 y 10 := by
  have b := lt_of_lt_of_le (by decide +kernel : 1 < (2:ℕ)^4096) big
  constructor
  · intro m p h
    apply short_scale b p (by norm_num)
    have u : (m:ℝ) ≤ 9 := by exact_mod_cast show m ≤ 9 by omega
    linarith only [u]
  · have u := rate16 big (by decide : 1 ≤ 10) (by decide)
    norm_num at u
    unfold balanceAt allowance
    linarith only [u,forecast_gt b]


#print axioms first_multiple

end
end PrimeWindows.Benchmark.Marked
