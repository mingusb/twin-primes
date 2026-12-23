module
public import MathlibNt.SieveTheory.Chen.Representations
public import Mathlib.Topology.MetricSpace.ThickenedIndicator
public import MathlibNt.SieveTheory.Selberg.Liu.LiuSelbergDenominatorAsymptotic
public import MathlibNt.SieveTheory.Distribution.LiuPan.LiuPanPrimePowerCharacters
public import MathlibNt.SieveTheory.Distribution.BombieriVinogradov
public import MathlibNt.SieveTheory.LinearSieve.UpperRosserDensity

@[expose] public section


/-!
# Chen weights and representation counts

Exact divisibility, prime-power and triple-factor weights, historical representation
counts, corrected lower cutoffs, and uniform control of the singular-series tail.

All declarations retain the `MathlibNt.SieveTheory.SwitchingPrinciple` namespace.
-/

/-
! # MathlibNt.SieveTheory.SwitchingPrinciple

## Switching Principle

The switching principle is a central technique in the proof of Chen's theorem. Chen Jingrun
introduces a weight function w(n) to turn the condition "N-p has at most two prime factors" into estimates accessible to sieve methods.

**Main idea** (Chen 1973, Liu 2022):

1. **W(N)**: the count of primes p satisfying the sieve conditions
   - N-p has no prime factor ≤ N^(1/10)
   - N-p has at most one prime factor in (N^(1/10), N^(1/3)]
   - The Jurkat-Richert lower bound gives W(N) ≥ 2.6408 𝔖(N) N/log²N

2. **Ω**: historical switched sum over admissible source pairs
   - Ω = Σ_a Σ_{ap₃ ≤ N, N-ap₃ prime} f(a)
   - f(a) is the indicator of a = p₁p₂ satisfying the range conditions
   - The Selberg sieve gives Ω ≤ 3.9404 𝔖(N) N/log²N

3. **Historical numerical inequality**: W(N) - Ω/2 > 0
   - W(N) - Ω/2 ≥ (2.6408 - 3.9404/2) 𝔖(N) N/log²N
   - = 0.6706 𝔖(N) N/log²N > 0
   - this implies Chen only with an additional multiplicity-correct counting
     theorem; the source-pair multiplicity is not uniformly two

References:
  - Chen, J.R. (1973), Sci. Sinica 16, 157-176
  - Liu, Z. (2022), arXiv:2203.07871
  - Nathanson, "Additive Number Theory", GTM 164, Ch. 10
-/

open scoped ArithmeticFunction.Moebius
open scoped ArithmeticFunction.zeta

set_option maxHeartbeats 6000000

namespace MathlibNt.SieveTheory.SwitchingPrinciple

open Real Finset
open MeasureTheory intervalIntegral

open scoped Classical
open scoped Asymptotics

namespace Internal
end Internal

open Internal

/-! ## Weight function w(n) -/

/-- Exact prime-power divisibility: q^k ∥ n means q^k | n but q^(k+1) ∤ n. -/
def exactDiv (q k n : ℕ) : Prop :=
  q ^ k ∣ n ∧ ¬ q ^ (k + 1) ∣ n

/-- Sum of the multiplicities of prime powers exactly dividing n, with primes in [z, y):
  Σ_{z ≤ q < y, q prime, q^k ∥ n} k. -/
noncomputable def primePowerSum (n z y : ℕ) : ℝ :=
  ((range y).filter (fun q => q.Prime ∧ z ≤ q ∧
    ∃ k : ℕ, 1 ≤ k ∧ exactDiv q k n)).sum (fun q =>
      -- Take the largest k for which q^k | n, namely the multiplicity of q.
      (n.factorization q : ℝ))

/-- Triple-factorization count: Σ_{p₁p₂p₃ = n, z ≤ p₁ < y ≤ p₂ ≤ p₃} 1.

Note: the non-strict inequality p₂ ≤ p₃ correctly counts n = q * r²
(the case p₂ = p₃ = r). The original condition p₂ < p₃ would omit these factorizations. -/
noncomputable def tripleFactorCount (n z y : ℕ) : ℝ :=
  (Finset.card ((Finset.range (n + 1)).filter (fun p₁ =>
    p₁.Prime ∧ z ≤ p₁ ∧ p₁ < y ∧
    ∃ p₂ p₃, p₂.Prime ∧ p₃.Prime ∧ y ≤ p₂ ∧ p₂ ≤ p₃ ∧
      p₁ * p₂ * p₃ = n ∧ p₁ < p₂ ∧ p₂ ≤ p₃)) : ℝ)
















/-! ## Definition of W(N) -/



/-! ## Definition of Ω (the switched sum) -/


/-! ## The key inequality -/


/-- Corrected lower sieve cutoff.  The `max 2` removes the small-`N`
degeneracy of the historical floor cutoff. -/
noncomputable def correctedChenZ (N : ℕ) : ℕ :=
  max 2 (Nat.floor ((N : ℝ) ^ (1 / 10 : ℝ)))



namespace Internal

/-! ## Uniform lower bound for the truncated singular series: 𝔖_trunc ≥ c·𝔖 -/


end Internal

namespace Internal


end Internal

namespace Internal


end Internal

namespace Internal


end Internal


namespace Internal


end Internal

namespace Internal


end Internal


namespace Internal


end Internal


end MathlibNt.SieveTheory.SwitchingPrinciple
