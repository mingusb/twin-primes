import MarkVariables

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
def OtherRows : Prop :=
  ∀ η : ℝ, 0 < η → ∀ᶠ x : ℕ in atTop,
    (rest-η)*forecast x ≤ 4*chenCount x + charges x + singles x

/-- The analytic estimate proved in the text using the common residual
weight. The subtracted correction is entirely above t = 3/10. -/
def NewRows : Prop :=
  ∀ η : ℝ, 0 < η → ∀ᶠ x : ℕ in atTop,
    singles x ≤ (linearPrice-0.002741819+η)*forecast x

theorem full (h : OtherRows) (k : NewRows) (m : MassInput)
    (a : Cost 3.26566 oldSum) : LargePool 1.2826397587 := by
  let η : ℝ := 1/10^12
  have e : 0 < η := by norm_num [η]
  have margin :
      4*1.2826397587 ≤ (rest-η)-(linearPrice-0.002741819+η)
        -(3.26566*total-oldSum+η) := by
    unfold rest subtotal oldSum η
    unfold MassInput at m
    linarith only [m,discount]
  filter_upwards [h η e,k η e,a η e] with x u v w
  have z := mul_le_mul_of_nonneg_right margin (forecast_ge x)
  rw [sub_mul,sub_mul] at z
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < 4 by norm_num)
  rw [← mul_assoc]
  exact z.trans (by linear_combination u + v + w)

theorem quarter (l : LargePool 1.2826397587) (s : StripPrice 3 4 K) :
    SmallPool 0.347475438 :=
  PairBand.pool_bound l s (by norm_num [K]; linarith only [ratio34])

/-- An independent replacement for the strip estimate may be used
without changing the one-mark calculation. -/
theorem other_price (l : LargePool 1.2826397587) (s : StripPrice 3 4 3.236490787) :
    SmallPool 0.351559379 :=
  PairBand.pool_bound l s (by linarith only [ratio34])

def combined (c : Cited) (t : CountLimit (price area)) (u : OtherRows) (v : NewRows) :
    Policy :=
  let l := full u v c.mass (sums c)
  ⟨3.1870248585,1.2826397587,0.347475438,K,ceiling t,l,quarter l c.strip,c.strip⟩

theorem allowance_gain (ε : ℝ) (x y : ℕ) :
    allowance 3.1870248585 0.347475438 ε x y - allowance 3.1870248585 0.345451835 ε x y =
    0.002023603*forecast x := by unfold allowance; ring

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

theorem test (a : CountLimit 3.1870248585) (l : LargePool 1.2826397587)
    (s : StripPrice 3 4 K) {ε : ℝ} (pos : 0 < ε)
    (need : QuarterBudget 3.1870248585 0.347475438 ε) :
    PaperLib.Nat.TwinPrimeConjecture :=
  solve_quarter a (quarter l s) pos need

#print axioms full
#print axioms combined
#print axioms first_multiple
#print axioms test

end
end PrimeWindows.Benchmark.Marked
